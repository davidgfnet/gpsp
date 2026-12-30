#ifndef SUPERCARD_H
#define SUPERCARD_H

// Supercard (SD/Lite/CF) and SuperChis emulation, for firmware development.
// Selected via GPSP_SUPERCARD=chis|sd|lite|cf|none (default chis).

extern bool sc_active;

void sc_init(void);
void sc_reset(void);
s32 sc_load_rom(const char *name);
const u8 *sc_rom_header(void);
u8 *sc_rom_page(u32 idx);
u32 sc_sram_offset(void);

u32 sc_read8(u32 address);
u32 sc_read16(u32 address);
u32 sc_read32(u32 address);
void sc_write(u32 address, u32 value, unsigned size);

#endif
