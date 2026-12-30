// Supercard SD/Lite/CF and SuperChis emulation (quick & dirty, for firmware
// development). Selected via GPSP_SUPERCARD=chis|sd|lite|cf|none (default chis).
// SD/CF card image: GPSP_SDCARD (default sdcard.img), writes are only persisted
// if GPSP_SDCARD_PERSIST=1.

#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include "common.h"
#include "streams/file_stream.h"
#include "supercard.h"

typedef enum { SC_CHIS, SC_SD, SC_LITE, SC_CF } sc_type;

typedef struct {
  const char *name;
  sc_type type;
  u32 flash_size;
  bool addrperm;     // Flash address lines are scrambled (SD/CF)
} sc_model;

static const sc_model sc_models[] = {
  { "chis", SC_CHIS, 128*1024*1024, false },
  { "sd",   SC_SD,   512*1024,      true  },
  { "lite", SC_LITE, 512*1024,      false },
  { "cf",   SC_CF,   512*1024,      true  },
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

// SD card image
static u8 *sdcardmap;
static u64 sdcardsize;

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

  switch (model->type) {
  case SC_CHIS:
    if ((value >> 8) == 0) {
      // Upper nibble masks out bits that should not be updated
      if (!(value & 0x80))
        sram_bank = (value & 0x8) ? 1 : 0;
      if (!(value & 0x40))
        write_en = value & 0x4;
      if (!(value & 0x20))
        media_en = value & 0x2;
      if (!(value & 0x10))
        map_sdram = value & 0x1;
    }
    else if ((value >> 8) == 1) {
      // NOR mapping: 8 entries (4MiB blocks), pushed as a queue
      memmove(&nor_map[0], &nor_map[1], 7);
      nor_map[7] = value & 0x1F;
    }
    break;
  case SC_LITE:
    if (value >> 8)
      return;     // Ignore extended Lite modes
    /* fallthrough */
  case SC_SD:
  case SC_CF:
    map_sdram = value & 0x1;
    media_en  = value & 0x2;
    write_en  = value & 0x4;
    sram_bank = (value & 0x4) ? 1 : 0;   // Bit 2 doubles as SRAM bank
    break;
  };

  sc_remap();
}

/* SD card (native SD bus, bit-banged through the CPLD) */

enum SDstate {
  ScanCmd = 0,
  ReadCmd = 1,
  WriteResp = 2,
};

enum SDBlkstate {
  SDBusy = 0,           // Make it seem busy (return 0x100)
  SDDataRead,           // Feeding data and clocking
  SDWaitData,           // Wait for write data
  SDDataWrite,          // Getting data and clocking
  SDDataWriteToken,     // Return 8 bit token
};

static enum SDstate sdst;
static enum SDBlkstate blkstate;
static u32 cmdbits, sdrespsz, clkcnt, bytesread, nibcnt, tokenbits;
static u8 sdcmd[6], sdresp[32], wrbyte;
static u64 foffset;

#define SD_DATA0    0x100

static u8 sd_byte(u64 off) {
  return off < sdcardsize ? sdcardmap[off] : 0xFF;
}

static void sd_resp(unsigned bytes, const u8 *data) {
  // Response bits are sent MSB first, starting from the last byte
  for (unsigned i = 0; i < bytes; i++)
    sdresp[i] = data[bytes - 1 - i];
  sdrespsz = bytes * 8;
  sdst = WriteResp;
}

static void sd_command(void) {
  u32 arg = (sdcmd[1] << 24) | (sdcmd[2] << 16) | (sdcmd[3] << 8) | sdcmd[4];
  u32 cmd = sdcmd[0] & 0x3F;

  switch (cmd) {
  case 0:    // Reset
    sd_resp(1, (u8[]){ 0x01 });
    break;
  case 8:    // SDCv2 detection, echo pattern + voltage
    sd_resp(5, (u8[]){ 0x08, 0x00, 0x00, 0x01, sdcmd[4] });
    break;
  case 55:   // App specific command
    sd_resp(6, (u8[]){ 55, 0, 0, 0, 0, 0xFF });
    break;
  case 41:   // OCR: ready + SDHC
  case 58:
    sd_resp(6, (u8[]){ 0x3F, 0xC0, 0, 0, 0, 0xFF });
    break;
  case 2: {  // CID
    u8 cid[17] = { 0x3F };
    cid[16] = 0xFF;
    sd_resp(17, cid);
    break;
  }
  case 3:    // RCA
    sd_resp(6, (u8[]){ 3, 0x12, 0x34, 0, 0, 0xFF });
    break;
  case 9:    // CSD (v2, SDHC)
    sd_resp(6, (u8[]){ 0x3F, 1 << 6, 0, 0, 0, 0xFF });
    break;
  case 13:   // Status: tran state + ready
    sd_resp(6, (u8[]){ 13, 0, 0, 0x09, 0, 0 });
    break;
  case 17:   // Block reads (SDHC addressing)
  case 18:
    sd_resp(1, (u8[]){ 0 });
    foffset = 512ULL * arg;
    blkstate = SDBusy;
    bytesread = clkcnt = 0;
    break;
  case 24:   // Block writes
  case 25:
    sd_resp(1, (u8[]){ 0 });
    foffset = 512ULL * arg;
    blkstate = SDWaitData;
    bytesread = clkcnt = 0;
    break;
  default:   // 6, 7, 12, 16, 23...
    sd_resp(1, (u8[]){ 0 });
    break;
  };
}

static void sd_cmd_write(u16 value) {
  u32 bit = (value >> 7) & 1;
  if (sdst == ScanCmd) {
    if (!bit) {
      memset(sdcmd, 0, sizeof(sdcmd));
      sdst = ReadCmd;
      cmdbits = 1;
    }
  }
  else if (sdst == ReadCmd) {
    sdcmd[cmdbits >> 3] |= bit << (7 - (cmdbits & 7));
    if (++cmdbits == 48)
      sd_command();
  }
}

static u16 sd_cmd_read(void) {
  if (sdst == WriteResp) {
    if (sdrespsz) {
      sdrespsz--;
      return (sdresp[sdrespsz >> 3] >> (sdrespsz & 7)) & 1;
    }
    sdst = ScanCmd;
  }
  return 1;
}

static void sd_clock(unsigned c) {
  while (c--) {
    switch (blkstate) {
    case SDBusy:
      if (++clkcnt > 32) {
        clkcnt = 0;
        blkstate = SDDataRead;
      }
      break;
    case SDDataRead:
      if (bytesread >= 512) {
        clkcnt = bytesread = 0;
        blkstate = SDBusy;
      }
      else if (++clkcnt >= 2) {
        foffset++;
        clkcnt -= 2;
        bytesread++;
      }
      break;
    case SDDataWriteToken:
      tokenbits <<= 1;
      if (++clkcnt > 8) {
        blkstate = SDWaitData;    // Ready for the next block
        bytesread = 0;
      }
      break;
    default:
      break;
    };
  }
}

// DAT lines, as a 16 bit shift register (4 bits per clock)
static u16 sd_data_read(void) {
  sd_clock(1);

  if (blkstate == SDDataWriteToken)
    return tokenbits & SD_DATA0;
  if (blkstate == SDBusy && clkcnt == 32)
    return 0x0;   // Start bit
  if (blkstate != SDDataRead)
    return 0xF00;

  return (sd_byte(foffset) << 8) | sd_byte(foffset ? foffset - 1 : 0);
}

// Data is written one nibble at a time (DAT3-0)
static void sd_data_nibble(u8 n) {
  if (blkstate == SDWaitData) {
    if (n == 0) {     // Start bit
      blkstate = SDDataWrite;
      nibcnt = 0;
    }
  }
  else if (blkstate == SDDataWrite) {
    if (nibcnt == (512 + 8) * 2) {    // Data + CRC, end bit follows
      blkstate = SDDataWriteToken;
      tokenbits = 0xEB;      // 111.0.010.1 (data accepted)
      clkcnt = 0;
      return;
    }
    if (nibcnt < 512 * 2) {
      if (nibcnt & 1) {
        if (foffset < sdcardsize)
          sdcardmap[foffset] = wrbyte | n;
        foffset++;
      }
      else
        wrbyte = n << 4;
    }
    nibcnt++;
  }
  else if (blkstate == SDDataWriteToken) {
    clkcnt++;
    tokenbits <<= 1;
  }
}

static void sd_data_byte(u8 b) {
  sd_data_nibble(b >> 4);
  sd_data_nibble(b & 0xF);
}

static void sd_data_write(u32 value, unsigned size) {
  if (size == 32) {
    if (model->type == SC_LITE) {
      // Each halfword clocks one nibble (D7-4)
      sd_data_nibble((value >> 4) & 0xF);
      sd_data_nibble((value >> 20) & 0xF);
    }
    else
      sd_data_byte(value);    // A full byte per 32 bit write
  }
  else
    sd_data_nibble((value >> 4) & 0xF);
}

// Lite/Chis 32 bit data port: the CPLD clocks the card for us.
// Chis only has fast read path (write is lite-only)
static u16 lite_port_read(void) {
  if (blkstate == SDBusy && clkcnt == 32) {
    sd_clock(1);      // First access after the start bit is a dummy
    return 0;
  }
  if (blkstate != SDDataRead) {
    sd_clock(4);
    return 0xFFFF;
  }
  u16 ret = sd_byte(foffset) | (sd_byte(foffset + 1) << 8);
  sd_clock(4);
  return ret;
}

static void lite_port_write(u32 value, unsigned size) {
  for (unsigned i = 0; i < size / 8; i++)
    sd_data_byte(value >> (i * 8));
}

/* CF card (ATA task file: A17-19 select the register, A23 the control block) */

static u8 cfreg[8];      // Reg 1 holds the error, reg 7 the last command
static u8 *cfptr;        // Transfer data pointer
static u32 cfcount;      // Bytes left to transfer
static u8 cfid[512];     // Identify data

static void cf_identify(void) {
  u32 sectors = MIN(sdcardsize / 512, 0x0FFFFFFF);
  char name[41];
  snprintf(name, sizeof(name), "%-40s", "gpSP CF card");

  address16(cfid, 0*2)  = eswap16(0x848A);      // CF card signature
  for (unsigned i = 0; i < 40; i++)
    cfid[27*2 + (i ^ 1)] = name[i];             // Model name (byte swapped)
  address16(cfid, 49*2) = eswap16(0x0200);      // LBA supported
  address32(cfid, 60*2) = eswap32(sectors);     // Addressable sectors
}

static void cf_command(u8 cmd) {
  u32 lba = cfreg[3] | (cfreg[4] << 8) | (cfreg[5] << 16) | ((cfreg[6] & 0xF) << 24);
  u32 size = (cfreg[2] ? cfreg[2] : 256) * 512;

  cfreg[7] = cmd;
  cfreg[1] = 0;
  cfcount = 0;

  if (cmd == 0xEC) {       // Identify
    cf_identify();
    cfptr = cfid;
    cfcount = sizeof(cfid);
  }
  else if ((cmd & 0xFE) != 0x20 && (cmd & 0xFE) != 0x30)   // Read/Write sectors
    cfreg[1] = 0x04;       // Aborted
  else if (512ULL * lba + size > sdcardsize)
    cfreg[1] = 0x10;       // Sector not found
  else {
    cfptr = &sdcardmap[512ULL * lba];
    cfcount = size;
  }
}

static u16 media_read16(u32 a) {
  u16 ret = (a & 2) ? 0xDEAD : 0xDA7A;

  if (model->type == SC_CF) {
    u32 reg = (a >> 17) & 7;
    if ((a & 0x800000) || reg == 7)    // Status: RDY, DSC, DRQ, ERR
      ret = 0x50 | (cfcount ? 0x08 : 0) | (cfreg[1] ? 0x01 : 0);
    else if (reg)
      ret = cfreg[reg];
    else if (cfcount) {
      ret = cfptr[0] | (cfptr[1] << 8);
      cfptr += 2;
      cfcount -= 2;
    }
  }
  else {
    switch ((a >> 20) & 0xF) {
    case 0x0:
    case 0x1:
      ret = sd_data_read();
      break;
    case 0x2:
      if (model->type != SC_SD)
        ret = lite_port_read();
      break;
    case 0x8:
      ret = sd_cmd_read();
      break;
    };
  }

  return ret;
}

static void media_write(u32 a, u32 value, unsigned size) {
  if (model->type == SC_CF) {
    u32 reg = (a >> 17) & 7;
    if (a & 0x800000) {
      if (reg == 6 && (value & 0x04))      // Device control: soft reset
        cfcount = cfreg[1] = 0;
    }
    else if (reg == 7)
      cf_command(value);
    else if (reg > 1)
      cfreg[reg] = value;
    else if (!reg && (cfreg[7] & 0xFE) == 0x30) {
      for (unsigned i = 0; i < size && cfcount; i += 16, cfcount -= 2) {
        *cfptr++ = value >> i;
        *cfptr++ = value >> (i + 8);
      }
    }
  }
  else {
    switch ((a >> 20) & 0xF) {
    case 0x0:
      sd_data_write(value, size);
      break;
    case 0x1:
      sd_clock(size == 32 ? 2 : 1);
      break;
    case 0x2:
      if (model->type == SC_LITE)
        lite_port_write(value, size == 8 ? 16 : size);
      break;
    case 0x8:
      sd_cmd_write(value);
      if (size == 32)
        sd_cmd_write(value >> 16);
      break;
    };
  }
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
  if (media_en && a >= 0x1000000)
    return media_read16(a);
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
  u32 low = sc_read_16(address);     // Media reads must happen in order
  return low | (sc_read_16(address + 2) << 16);
}

void sc_write(u32 address, u32 value, unsigned size) {
  u32 a = address & 0x1FFFFFF;

  if (a == 0x1FFFFFE && size == 16)
    cpld_write(value);

  if (media_en && a >= 0x1000000) {
    media_write(a, value, size);
    return;
  }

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
  sdst = ScanCmd;
  blkstate = SDBusy;
  sdrespsz = cmdbits = clkcnt = bytesread = 0;
  cfcount = cfreg[1] = 0;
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

  // SD card image
  const char *img = getenv("GPSP_SDCARD");
  const char *persist = getenv("GPSP_SDCARD_PERSIST");
  bool shared = persist && atoi(persist);
  int fd = open(img ? img : "sdcard.img", shared ? O_RDWR : O_RDONLY);
  struct stat st;
  if (!sdcardmap && fd >= 0 && !fstat(fd, &st)) {
    sdcardmap = mmap(NULL, st.st_size, PROT_READ | PROT_WRITE,
                     shared ? MAP_SHARED : MAP_PRIVATE, fd, 0);
    if (sdcardmap == MAP_FAILED)
      sdcardmap = NULL;
    else
      sdcardsize = st.st_size;
  }
  if (fd >= 0)
    close(fd);
  printf("SD card image: %llu bytes%s\n", (unsigned long long)sdcardsize,
         shared ? " (persistent)" : "");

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
