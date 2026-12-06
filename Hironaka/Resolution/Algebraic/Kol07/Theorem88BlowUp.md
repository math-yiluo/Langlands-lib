# Theorem 88 for one blow-up

Module `Hironaka.Resolution.Algebraic.Kol07.Theorem88BlowUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of fixed dimension over a characteristic-zero field, Z a smooth center contained in a smooth divisor S, and I of order at least m along Z. For s ≤ m, `derivativeIter_markedTransform_eq_iSup` identifies the s-fold derivative ideal of the marked transform of (I, m) with the sum over j ≤ s of the (s − j)-fold logarithmic derivatives, along the strict transform of S, of the marked transform of (DʲI, m − j). This is the one-blow-up formula of Kollár’s Theorem 88.

For the forward inclusion it suffices to check closed stalks. Off the center the j = s summand suffices. Over the center, flag coordinates and an affine blow-up chart identify the transform ideal (`stalkIdeal_markedTransform_eq_map_transformIdeal`) and express the strict transform by saturation (`stalkIdeal_strictTransform_eq_map_span_colon`). When the pivot is the equation of S, the strict transform misses the stalk and the j = 0 summand suffices. Otherwise, ordinary differentiation is bounded by the localized chart derivative calculation, whose terms are logarithmic along the strict transform. The reverse inclusion follows from the marked-transform derivative bound and inclusion of logarithmic in ordinary derivatives.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Theorem88BlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
