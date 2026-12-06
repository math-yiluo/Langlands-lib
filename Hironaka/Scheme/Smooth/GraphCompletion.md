# Completions of an étale neighbourhood pair

Module `Hironaka.Scheme.Smooth.GraphCompletion`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an étale map with an isomorphism on residue fields at q, `bijective_completionMap_stalkMap` makes the induced map on maximal-ideal-adic completions bijective. Flatness and the étale formula for extension of the maximal ideal reduce the comparison to the local-ring completion theorem. After transporting the base point as needed, `bijective_completionMap_stalkHom` and its primed counterpart apply to the two maps of an étale neighborhood pair.

The lemmas `map_completionMap_stalkHom` and `map_completionMap_stalkHom'` identify the images of a completed ideal under these completion maps with the completions of the two inverse image stalk ideals. Hence `map_adicCompletion_stalkIdeal_comap_eq_iff` compares equality of the two completed inverse image ideals with invariance under the formal automorphism relating the completion identifications.

For a pair attached to two coordinate systems u and v, the identities on germs and the coordinate identity ψ^*(uᵢ) = ψ'^*(vᵢ) show that `formalAutomorphism_germ` sends the completed germ ûᵢ to v̂ᵢ. In `formalAutomorphism_cohenEquivOfResidue_X`, for X locally Noetherian, a coefficient field of the stalk at p, germs of the uᵢ generating its maximal ideal and n = dim 𝒪_{X,p}, the same reads φ(xᵢ) = v̂ᵢ under the Cohen isomorphism κ(p)⟦x⟧ ≅ Ô_{X,p} with xᵢ ↦ ûᵢ.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/GraphCompletion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
