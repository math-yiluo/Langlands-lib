# Regular systems of parameters along a smooth stalk map

Module `Hironaka.Scheme.BlowUpSequence.SmoothParameters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a formally smooth A → B of k-algebras, `exists_derivation_extend` extends every k-derivation of A into a B-module M to a k-derivation of B: by the Jacobi–Zariski sequence, B ⊗_A Ω_{A/k} → Ω_{B/k} is a split injection (H¹(L_{B/A}) = 0 and Ω_{B/A} projective), so the induced functional extends. In a local ring, derivations into the residue field kill 𝔪² (`derivation_apply_eq_zero_of_mem_sq`), so elements w_j of 𝔪 with derivations D_i satisfying D_i(w_j) = δ_ij have linearly independent classes in 𝔪/𝔪² (`linearIndependent_toCotangent_of_derivations_residueField`).

For a local formally smooth k-algebra map A → B between regular local rings, with the residue field of A formally smooth over k, `exists_isRegularSystemOfParameters_extend` extends the images of a regular system of parameters z of A (`HironakaIsRegularSystemOfParameters`) to one of B. The conclusion gives a regular system of parameters w of B and an injection σ with w(σ i) equal to the image of z i. The classes of the z i form a basis of 𝔪_A/𝔪_A², which injects into κ(A) ⊗ Ω_{A/k}; dual derivations A → κ(A), pushed to κ(B) and extended to B, show the images independent in 𝔪_B/𝔪_B², and an independent family there extends to a regular system of parameters. On schemes over a perfect field, `exists_isRegularSystemOfParameters_stalkMap` applies this at the stalk map 𝒪_{X,h y} → 𝒪_{Y,y} of a smooth h : Y → X with X smooth over k; both stalks are regular, the stalk map is formally smooth, and the residue field of 𝒪_{X,h y} is formally smooth over k because it is essentially of finite type over the perfect field k (`essFiniteType_stalk_of_locallyOfFiniteType`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/SmoothParameters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
