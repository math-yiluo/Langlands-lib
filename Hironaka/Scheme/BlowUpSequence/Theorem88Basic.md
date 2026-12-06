# Theorem 88: the parts that need no coordinates

Module `Hironaka.Scheme.BlowUpSequence.Theorem88Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The ring identity `logDerivativeIter_top` equates iterated logarithmic derivatives along the unit ideal with ordinary iterated derivatives. On a scheme locally of finite type over the field, `stalkIdeal_logDerivativeIter_of_notMem_support` gives the analogous identity of stalks at points off the support of S. On the scheme, `logDerivativeIter_logDerivativeIter` adds iteration counts by composition.

For a family of ideals indexed by j ≤ s whose total transforms are divisible by the c-th power of the exceptional ideal, `markedTransform_iSup_le` bounds the marked transform of their sum by the sum of their marked transforms. In the proof, inverse image preserves sums and multiplication by the common exceptional power distributes over them; colon by that invertible power recovers the sum.

For an order-at-least-m sequence over a characteristic-zero field on a smooth ambient scheme of fixed dimension, and j ≤ s ≤ m, `logDerivativeIter_markedTransformSeq_le_derivativeIter` bounds the (s−j)-fold logarithmic derivative of the stage transform of the j-fold ordinary derivative at mark m−j by the s-fold ordinary derivative of the stage transform of I at mark m. The logarithmic derivative on the left is taken along the strict transform at that stage of an arbitrary ideal sheaf S. The proof bounds logarithmic derivatives by ordinary ones, uses the derivative-transform inclusion and combines the iteration counts.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Theorem88Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
