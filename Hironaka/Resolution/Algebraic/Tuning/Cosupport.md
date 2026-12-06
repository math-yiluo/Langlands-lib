# The cosupport of the tuned ideal

Module `Hironaka.Resolution.Algebraic.Tuning.Cosupport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a scheme smooth of fixed relative dimension over a characteristic-zero field, let the original mark `m` and tuned mark `s` be positive. `ord_W_eq_zero_of_ord_lt` proves that `W_s(I)` has order `0` at a point where the original order is below `m`: the maximal-contact ideal is then the unit ideal in that stalk, and its `s`-th power lies in `W_s(I)`. Conversely at original order at least `m`, the coefficient ideal has order at least `s`, by the weighted derivative estimates. `le_ord_W_iff` expresses this pointwise, and `cosupp_W` identifies the two cosupports. `support_W` identifies the ordinary support of the tuned ideal with the original cosupport as well: its order is either zero or at least `s`. No maximal-order equality for `I` is required.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/Cosupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
