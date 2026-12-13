// Supercard SD/Lite and SuperChis emulation (quick & dirty, for firmware
// development). Selected via GPSP_SUPERCARD=chis|sd|lite|none (default chis).

#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include "common.h"
#include "streams/file_stream.h"
#include "supercard.h"

typedef enum { SC_CHIS, SC_SD, SC_LITE } sc_type;

typedef struct {
  const char *name;
  sc_type type;
  u32 flash_size;
  bool addrperm;     // Flash address lines are scrambled (SD)
} sc_model;

static const sc_model sc_models[] = {
  { "chis", SC_CHIS, 128*1024*1024, false },
  { "sd",   SC_SD,   512*1024,      true  },
  { "lite", SC_LITE, 512*1024,      false },
};

#define SDRAM_SIZE   (32*1024*1024)
#define FLASH_MAX    (128*1024*1024)

bool sc_active = false;
static const sc_model *model;
static u8 *sdram, *flash;

// CPLD state
static bool map_sdram, write_en, media_en;
static u32 sram_bank;
static u8 nor_map[8];
static u16 modeq[2];

static void sc_remap(void);

/* NOR flash (AMD command set + CFI) */

enum FlashState {
  FlashIdle = 0,
  FlashCFI,
  FlashUnlock1,
  FlashUnlock2,
  FlashErase1,
  FlashErase2,
  FlashErase3,
  FlashProgram,
  FlashProgramBufferSize,
  FlashProgramBuffer,
  FlashProgramBufferConfirm,
  FlashID,
};

static enum FlashState flst;
static u32 flbaddr, flpaddr, flwbsz, flwbof;
static u16 flwrbuf[128];
static u16 flash_cfi[64];
static u16 perm_inv[512];

#define FLASH_ID_MANUF   0xdead
#define FLASH_ID_DEVICE  0xc48d

// Matches superfw's addr_perm() (halfword addresses)
static u32 addr_perm(u32 a) {
  return (a & 0xFFFFFE02) |
         ((a & 0x001) << 7) | ((a & 0x004) << 4) | ((a & 0x008) << 2) |
         ((a & 0x010) >> 4) | ((a & 0x020) >> 3) | ((a & 0x040) << 2) |
         ((a & 0x080) >> 3) | ((a & 0x100) >> 5);
}

static bool flash_query(void) {
  return flst == FlashID || flst == FlashCFI;
}

// Window offset to flash offset (data lines are not scrambled)
static u32 flash_offset(u32 a) {
  a &= 0x1FFFFFF;
  if (model->type == SC_CHIS)
    return nor_map[a >> 22] * (4*1024*1024) + (a & 0x3FFFFF);
  return a & (model->flash_size - 1);
}

// Halfword address as seen by the flash chip (for commands/queries)
static u32 flash_cmd_addr(u32 a) {
  u32 a16 = (a & 0x1FFFFFF) >> 1;
  if (model->addrperm)
    a16 = (a16 & ~0x1FF) | perm_inv[a16 & 0x1FF];
  return a16;
}

static u16 flash_query_read(u32 a) {
  u32 a16 = flash_cmd_addr(a);
  if (flst == FlashID)
    return (a16 & 1) ? FLASH_ID_DEVICE : FLASH_ID_MANUF;
  return flash_cfi[a16 & 63];
}

static void flash_write(u32 a, u16 value) {
  bool wasq = flash_query();
  u32 a16 = flash_cmd_addr(a) & 0x7FF;

  switch (flst) {
  case FlashIdle:
    if (a16 == 0x555 && value == 0xAA)
      flst = FlashUnlock1;
    else if (a16 == 0x555 && value == 0x98)
      flst = FlashCFI;
    break;
  case FlashUnlock1:
    if (a16 == 0x2AA && value == 0x55)
      flst = FlashUnlock2;
    else if (!(a16 == 0x555 && value == 0xAA))
      flst = FlashIdle;
    break;
  case FlashUnlock2:
    if (a16 == 0x555 && value == 0x90)
      flst = FlashID;
    else if (a16 == 0x555 && value == 0x80)
      flst = FlashErase1;
    else if (a16 == 0x555 && value == 0xA0)
      flst = FlashProgram;
    else if (value == 0x25)
      flst = FlashProgramBufferSize;
    else
      flst = FlashIdle;
    break;
  case FlashProgram:
    address16(flash, flash_offset(a) & ~1) &= eswap16(value);
    flst = FlashIdle;
    break;
  case FlashProgramBufferSize:
    flwbsz = value + 1;
    flwbof = 0;
    flst = (flwbsz > 128) ? FlashIdle : FlashProgramBuffer;
    break;
  case FlashProgramBuffer:
    if (!flwbof)
      flbaddr = flpaddr = a;
    else {
      if (flpaddr + 2 != a)
        flst = FlashIdle;        // Invalid sequencing! Abort
      flpaddr = a;
    }
    flwrbuf[flwbof++] = value;
    if (flst == FlashProgramBuffer && flwbof == flwbsz)
      flst = FlashProgramBufferConfirm;
    break;
  case FlashProgramBufferConfirm:
    if (value == 0x29) {
      for (unsigned i = 0; i < flwbsz; i++)
        address16(flash, flash_offset(flbaddr + i*2) & ~1) &= eswap16(flwrbuf[i]);
    }
    flst = FlashIdle;
    break;
  case FlashErase1:
    flst = (a16 == 0x555 && value == 0xAA) ? FlashErase2 : FlashIdle;
    break;
  case FlashErase2:
    flst = (a16 == 0x2AA && value == 0x55) ? FlashErase3 : FlashIdle;
    break;
  case FlashErase3:
    if (value == 0x30)        // Sector erase (64KiB sectors)
      memset(&flash[flash_offset(a) & ~0xFFFF], 0xff, 64*1024);
    else if (a16 == 0x555 && value == 0x10)
      memset(flash, 0xff, model->flash_size);
    flst = FlashIdle;
    break;
  default:     // ID/CFI modes: any write resets
    flst = FlashIdle;
    break;
  };

  if (wasq != flash_query())
    sc_remap();
}

/* CPLD */

static void cpld_write(u16 value) {
  bool unlocked = (modeq[0] == 0xA55A && modeq[1] == 0xA55A);
  modeq[0] = modeq[1];
  modeq[1] = value;
  if (!unlocked)
    return;

  map_sdram = value & 0x1;
  media_en  = value & 0x2;
  write_en  = value & 0x4;
  sram_bank = (value & 0x4) ? 1 : 0;

  sc_remap();
}

/* Memory access */

u8 *sc_rom_page(u32 idx) {
  u32 a = (idx & 1023) << 15;
  return map_sdram ? &sdram[a] : &flash[flash_offset(a)];
}

static void sc_remap(void) {
  bool flq = !map_sdram && flash_query();
  for (u32 i = 0; i < 1024; i++) {
    // Leave pages that need special handling unmapped (slow path)
    u8 *ptr = (flq || (media_en && i >= 512)) ? NULL : sc_rom_page(i);
    memory_map_read[(0x08000000 >> 15) + i] = ptr;
    memory_map_read[(0x0A000000 >> 15) + i] = ptr;
    if (i < 512)
      memory_map_read[(0x0C000000 >> 15) + i] = ptr;
  }
}

u32 sc_sram_offset(void) {
  return sram_bank * 64*1024;
}

const u8 *sc_rom_header(void) {
  return flash;
}

static u16 sc_read_16(u32 address) {
  u32 a = address & 0x1FFFFFE;
  if (!map_sdram && flash_query())
    return flash_query_read(a);
  return readaddress16(sc_rom_page(a >> 15), a & 0x7FFF);
}

u32 sc_read8(u32 address) {
  return (sc_read_16(address) >> ((address & 1) * 8)) & 0xFF;
}

u32 sc_read16(u32 address) {
  return sc_read_16(address);
}

u32 sc_read32(u32 address) {
  return sc_read_16(address) | (sc_read_16(address + 2) << 16);
}

void sc_write(u32 address, u32 value, unsigned size) {
  u32 a = address & 0x1FFFFFF;

  if (a == 0x1FFFFFE && size == 16)
    cpld_write(value);

  if (!write_en)
    return;

  if (map_sdram) {
    u8 *page = sc_rom_page(a >> 15);
    if (size == 8)   // Byte writes show up on both bus halves
      address16(page, a & 0x7FFE) = eswap16((value & 0xFF) * 0x101);
    else if (size == 16)
      address16(page, a & 0x7FFE) = eswap16(value);
    else
      address32(page, a & 0x7FFC) = eswap32(value);
  }
  else if (size == 16)
    flash_write(a, value);
  else if (size == 32) {
    flash_write(a & ~3, value & 0xFFFF);
    flash_write((a & ~3) + 2, value >> 16);
  }
}

/* Init */

void sc_reset(void) {
  map_sdram = write_en = media_en = false;
  sram_bank = 0;
  memset(nor_map, 0, sizeof(nor_map));
  modeq[0] = modeq[1] = 0;
  flst = FlashIdle;
  sc_remap();
}

s32 sc_load_rom(const char *name) {
  RFILE *fd = filestream_open(name, RETRO_VFS_FILE_ACCESS_READ,
                              RETRO_VFS_FILE_ACCESS_HINT_NONE);
  if (!fd)
    return -1;

  memset(flash, 0xff, FLASH_MAX);
  filestream_read(fd, flash, model->flash_size);
  filestream_close(fd);

  // Uninitialized SDRAM
  for (unsigned i = 0; i < SDRAM_SIZE; i++)
    sdram[i] = (u8)rand();

  sc_reset();
  return 0;
}

void sc_init(void) {
  const char *m = getenv("GPSP_SUPERCARD");
  if (!m)
    m = "chis";

  model = NULL;
  for (unsigned i = 0; i < sizeof(sc_models) / sizeof(sc_models[0]); i++)
    if (!strcmp(m, sc_models[i].name))
      model = &sc_models[i];

  sc_active = (model != NULL);
  if (!sc_active)
    return;

  printf("Emulating Supercard model: %s\n", model->name);
  if (!sdram)
    sdram = malloc(SDRAM_SIZE);
  if (!flash)
    flash = malloc(FLASH_MAX);

  for (u32 i = 0; i < 512; i++)
    perm_inv[addr_perm(i)] = i;

  // CFI info: uniform 64KiB sectors, 256 byte write buffer
  u32 sectors = model->flash_size / (64*1024) - 1;
  memset(flash_cfi, 0, sizeof(flash_cfi));
  flash_cfi[0x10] = 'Q';
  flash_cfi[0x11] = 'R';
  flash_cfi[0x12] = 'Y';
  flash_cfi[0x27] = __builtin_ctz(model->flash_size);
  flash_cfi[0x2A] = 8;
  flash_cfi[0x2C] = 1;
  flash_cfi[0x2D] = sectors & 0xFF;
  flash_cfi[0x2E] = sectors >> 8;
  flash_cfi[0x2F] = 0x00;
  flash_cfi[0x30] = 0x01;
}
