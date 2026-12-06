# The differential basis at an arbitrary point

Module `Hironaka.Scheme.Smooth.DifferentialBasisAny`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a field extension K/k and a separating transcendence basis, `exists_basis_kaehlerDifferential_of_isTranscendenceBasis` gives a K-basis of relative differentials by differentiating its elements. This uses the polynomial differential basis, localization to the rational function field and scalar extension along the separable algebraic part.

For X smooth of relative dimension n over a perfect field k and any point x, let A be the local ring at x with residue field κ, let y₀, …, y_{m−1} generate the maximal ideal with m = dim A (a regular system of parameters), and let z₀, …, z_{t−1} ∈ A have residues forming a transcendence basis of κ/k over which κ is separable. The theorem `exists_basis_tensor_kaehlerDifferential_sum` gives a basis of κ ⊗_A Ω(A/k) whose elements are the 1 ⊗ dyᵢ followed by the 1 ⊗ dzⱼ. The 1 ⊗ dyᵢ are the images of a basis of 𝔪/𝔪² under the injective conormal map, and the 1 ⊗ dzⱼ map to the basis dz̄ⱼ of Ω(κ/k); exactness of the conormal sequence makes the combined family linearly independent, and since dim κ ⊗ Ω(A/k) = m + t it is a basis. At nonclosed points the parameter differentials alone need not span.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/DifferentialBasisAny.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
