# The logarithmic derivative ideal sheaf: gluing, stalks, restriction, filtration

Module `Hironaka.Scheme.IdealSheaf.Derivative.LogarithmicSheaf`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The logarithmic derivative iterates are monotone in their input and bounded by the ordinary derivative iterates. For j < s, `logDerivativeIter_derivativeIter_le` bounds the result of j ordinary and then s−j logarithmic steps by the result of j+1 ordinary and then s−j−1 logarithmic steps, replacing one logarithmic step by its ordinary upper bound.

For a scheme locally of finite type over a field, the logarithmic ideal on each affine open is finitely generated and the differentials are finitely presented. The ring localization theorem gives compatibility on basic opens. This proves `ideal_logDerivative` and `stalkIdeal_logDerivative`, identifying the sheaf construction with the ring operation on affine sections and on stalks, and `stalkIdeal_logDerivativeIter` by iteration.

When X is smooth of fixed relative dimension over the field, `logDerivativeIter_comap_subschemeι` identifies the restriction to V(S) of the iterated logarithmic derivative D^r(−log S)(I) with the ordinary iterated derivative of the restricted ideal on V(S). On stalks the restriction map is surjective with kernel the stalk of S, and the ambient stalk has projective differentials by formal smoothness. The subscheme V(S) itself need not be smooth.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/LogarithmicSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
