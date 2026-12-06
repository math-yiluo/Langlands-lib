# The maximal coefficient ideal of an ideal sheaf

Module `Hironaka.Resolution.Algebraic.Tuning.Sheaf`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`IdealSheafData.W f I m s` is the maximal coefficient ideal relative to `f : X → Spec k` [Kol07, Definition 98]. It is the sum of the products `∏ⱼ (DʲI)^{eⱼ}` whose weight `∑ⱼ (m − j)eⱼ` is at least `s`, with `0 ≤ j ≤ m`. The parameter `m` is explicit; the definition does not assume `maxOrd I = m`.

`W_zero` gives the unit ideal, `pow_le_W` includes `I^c` for `s ≤ mc`, and `MC_pow_le_W` includes the `s`-th power of the maximal-contact ideal for positive `m`. `W_one` identifies the coefficient ideal at threshold one with the maximal-contact ideal, again for positive `m`, by selecting a factor of positive weight in every generator. `W_anti` gives antitonicity in `s`.

For a scheme smooth of fixed relative dimension over a characteristic-zero field, `stalkIdeal_W` computes the stalk by the same formula in regular coordinates whose derivations are linear over `k` and span the `k`-derivations. Stalks commute with the sums, products and powers, and the derivative comparison identifies the factors.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/Sheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
