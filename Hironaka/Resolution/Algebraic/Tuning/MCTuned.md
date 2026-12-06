# Maximal contact is unchanged by tuning: `MC_s(W_s(I)) = MC_m(I)`

Module `Hironaka.Resolution.Algebraic.Tuning.MCTuned`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme smooth of fixed relative dimension over a characteristic-zero field, `MC_W` proves `MC(W_s(I), s) = MC(I, m)` if `maxOrd I = m ≥ 1` and `s ≥ 1`. Both inclusions are checked at closed stalks by identifying the derivative and coefficient ideals with their regular-coordinate versions, then lifted to the sheaves. `MC_W_tuningParam` applies this to the positive canonical tuning parameter, and `isMaximalContact_W_tuningParam` transports a maximal-contact ideal `H` using the equality. The hypersurface need not be chosen again after this tuning.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/MCTuned.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
