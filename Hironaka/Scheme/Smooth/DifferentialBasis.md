# Differentials of a regular system of parameters at a closed point

Module `Hironaka.Scheme.Smooth.DifferentialBasis`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme smooth of fixed relative dimension over k, `essFiniteType_stalk` and `essFiniteType_residueField_stalk` give essential finite type of the stalk and residue field. The module of stalk differentials is finite by passage from standard smooth affine neighborhoods to the stalk.

Over a perfect field, at a closed point of a scheme of smooth relative dimension n, the residue field has transcendence degree zero by the dimension formula. The cotangent space of the local ring has dimension n by regularity, and `finrank_residueField_tensor_kaehler_stalk_of_isClosed` gives dimension n for the residue-field fiber of the relative differentials. The residue field κ is formally smooth over the perfect field k, so the conormal map 𝔪/𝔪² → κ ⊗ Ω[𝒪⁄k], ȳ ↦ 1 ⊗ dy, is injective, and since Ω[κ⁄k] = 0 both sides have dimension n. Thus in `exists_basis_tensor_kaehlerDifferential_of_span_eq_maximalIdeal`, the differentials of n generators of the maximal ideal give a basis in the residue fiber. The closed-point assertion avoids additional differential directions from a residue transcendence basis.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/DifferentialBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
