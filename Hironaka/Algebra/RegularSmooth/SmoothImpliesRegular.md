# Smooth at a prime implies regular

Module `Hironaka.Algebra.RegularSmooth.SmoothImpliesRegular`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a finite-type algebra S over a field k and a prime 𝔮, `IsSmoothAt.isRegularLocalRing` proves that smoothness at 𝔮 implies regularity of S_𝔮. There is no perfectness hypothesis. Localize away from an element outside 𝔮 to obtain a standard smooth presentation; the prime localization is unchanged.

In the standard smooth case (`IsStandardSmooth.isRegularLocalRing_localization_atPrime`), localize the polynomial presentation at the prime over 𝔮. The resulting polynomial localization is regular, and the defining relations generate the kernel of its map to S_𝔮. The invertible Jacobian minor makes the residue differentials of the relations independent: their coordinates along the chosen variables form the rows of an invertible matrix. Consequently the cotangent classes of the relations are independent, without needing injectivity of the conormal map. The regular-local quotient criterion now gives regularity.

For a standard smooth presentation of relative dimension d, `IsStandardSmoothOfRelativeDimension.finrank_residueField_tensor_kaehlerDifferential` gives dimension d for the fiber of the module of differentials at every prime, using freeness and the differential rank formula.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/SmoothImpliesRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
