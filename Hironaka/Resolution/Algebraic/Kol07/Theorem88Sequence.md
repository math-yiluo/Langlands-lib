# Theorem 88 along a blow-up sequence

Module `Hironaka.Resolution.Algebraic.Kol07.Theorem88Sequence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, let the ambient scheme be smooth of fixed dimension and B be an order-at-least-m sequence for (I, m, E). Let S be a smooth divisor whose successive strict transforms contain the centers. In `derivativeIter_markedTransformSeq_eq_iSup`, the s-fold derivative ideal of the stage-i marked transform of (I, m), for s ≤ m, equals the sum over j ≤ s of the (s − j)-fold logarithmic derivatives along the stage-i strict transform of S of the stage-i marked transforms of (DʲI, m − j).

Induction uses `derivativeIter_eq_iSup_logDerivativeIter` at stage zero. After the first blow-up the one-step formula gives a sum of logarithmic derivative ideals. `markedTransformSeq_iSup_le` distributes the needed bound through the tail under the required order inequalities; the logarithmic derivative bound through the sequence and composition of derivative iterates then give the forward inclusion. Monotonicity and the ordinary marked-transform derivative bound give the reverse inclusion. The marks vary with j, although all summands use the same sequence of centers.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Theorem88Sequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
