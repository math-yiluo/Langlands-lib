# The conormal map of a local algebra at its residue field

Module `Hironaka.Algebra.RegularSmooth.Cotangent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a local k-algebra (R, 𝔪) with residue field κ, `cotangentSpaceToTensor` is the κ-linear map 𝔪/𝔪² → κ ⊗_R Ω_{R/k}, sending [x] to 1 ⊗ dx. Identifying 𝔪 with the kernel of R → κ gives the conormal sequence ending in Ω_{κ/k}. The sequence is exact in the middle by `exact_cotangentSpaceToTensor_mapBaseChange`, and the last map is surjective by `mapBaseChange_residueField_surjective`.

If κ is formally smooth over k, `injective_cotangentSpaceToTensor` gives injectivity. Formal smoothness splits the square-zero extension R/𝔪² → κ as k-algebras; the conormal map gets a retraction from this section. If R is also essentially of finite type over k, `finrank_residueField_tensor_kaehlerDifferential` adds the two end dimensions to obtain the dimension of the middle term.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/Cotangent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
