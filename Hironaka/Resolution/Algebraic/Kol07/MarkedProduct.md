# Definition 60 iterated along a sequence: `Π^* I = I_r · ∏ Π^*_{r,j+1} F_j^m`

Module `Hironaka.Resolution.Algebraic.Kol07.MarkedProduct`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For any blow-up sequence and fixed mark m, `Hironaka.Sequence.exceptionalAt_pow_mul_markedTransformSeq_succ` gives the stepwise product formula when the mth power of the exceptional ideal divides the pullback of the current marked transform. It multiplies that exceptional power by the next marked ideal to recover the pullback, using the colon identity. `comap_composite_eq_markedTransformSeq_last_mul_prod` iterates the formula under the corresponding divisibility at every step: the total pullback of I is its final marked transform times the product of the mth exceptional powers, each pulled back from the stage immediately after its blow-up to the last stage. Induction pulls the first-step identity along the composite of the tail, then inserts the product from the tail formula. This result uses the divisibility hypotheses directly, without any smoothness or order-sequence assumption. See [Kol07, Definition 60] and [Kol07, 72].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/MarkedProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
