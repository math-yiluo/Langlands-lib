# The map induced on maximal-adic completions by a local homomorphism

Module `Hironaka.Algebra.Local.CompletionMap`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

A local ring map φ : A → B sends the n-th power of the maximal ideal into the corresponding power of B, hence induces maps of the quotients. `IsLocalRing.completionMap` is the homomorphism of maximal-ideal-adic completions obtained by gluing these compatible maps. It is characterized by reduction at every level (`IsLocalRing.completionMap_unique`), agrees with φ on elements of A, and preserves identities and composition. A ring isomorphism induces `IsLocalRing.completionEquiv`, with inverse induced by the inverse map.

For Noetherian local rings the completion map sends 𝔪_Âᵏ into 𝔪_B̂ᵏ (`IsLocalRing.map_maximalIdeal_pow_completionMap_le`), so it is a local homomorphism (`IsLocalRing.isLocalHom_completionMap`) and does not decrease element order (`IsLocalRing.ordElem_le_ordElem_completionMap`). It also commutes with the canonical identifications of residue fields (`IsLocalRing.residueField_map_completionMap_comp`). Thus if the residue-field map is bijective and A is a ℚ-algebra, the coefficient section of Â transports to a section in B̂ (`IsLocalRing.residue_completionMap_coefficientField`). No invertibility of the completion map itself is assumed for that transport.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CompletionMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
