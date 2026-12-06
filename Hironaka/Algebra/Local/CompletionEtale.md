# Completions along flat local homomorphisms with trivial residue extension

Module `Hironaka.Algebra.Local.CompletionEtale`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let φ : R → S be a local homomorphism of local rings with 𝔪_R S = 𝔪_S, and consider the level maps R/𝔪_Rⁿ → S/𝔪_Sⁿ. If φ is flat, they are injective (`IsLocalRing.quotientMap_injective_of_flat`): a flat local map is faithfully flat, so 𝔪_Sⁿ ∩ R = 𝔪_Rⁿ (`IsLocalRing.comap_maximalIdeal_pow_of_flat`). If the residue-field map is surjective, they are surjective (`IsLocalRing.quotientMap_surjective_of_surjective`): S = φ(R) + 𝔪_Sⁿ for all n, by induction, writing an element of 𝔪_Sⁿ = 𝔪_Rⁿ S modulo 𝔪_Sⁿ⁺¹ as the image of an element of 𝔪_Rⁿ.

For flat φ the completion map R̂ → Ŝ is injective (`IsLocalRing.completionMap_injective_of_flat`). With surjective residue map as well, the inverse level maps are compatible and assemble to `IsLocalRing.completionInv` : Ŝ → R̂, a right inverse of the completion map. `IsLocalRing.bijective_completionMap_of_flat_of_map_maximalIdeal`: if φ is flat, 𝔪_R S = 𝔪_S and the residue-field map is bijective, the map R̂ → Ŝ of maximal-adic completions is bijective ([Kol07, Definition 91]; [Wlo05, Lemma 2.6.5]). No Noetherian hypothesis is used, and the hypotheses are these three conditions rather than étaleness. Finally `IsLocalRing.map_completionMap_map`: the completion map carries IR̂ to φ(I)Ŝ.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CompletionEtale.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
