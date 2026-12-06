# Colon ideals of comaximal ideal sheaves

Module `Hironaka.Resolution.Algebraic.Wlo05.ColonCoprime`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`sup_eq_top_of_disjoint_support` makes two ideal sheaves comaximal if their supports are disjoint, since the support of their sum is the intersection. `ideal_sup_eq_top_of_sup_eq_top` transports comaximality to each affine open, where `mul_eq_inf_of_sup_eq_top` identifies product with intersection. `colon_mul_left_of_sup_eq_top` gives `(IJ : I) = J` under the same comaximality hypothesis: write `1 = a + b` with `a ∈ I`, `b ∈ J`, and for an element of the colon check both summands in `x = xa + xb` belong to `J`. The formula does not require `I` invertible.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/ColonCoprime.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
