# Derivatives and MC-invariance across the Cohen isomorphism

Module `Hironaka.Algebra.Local.CohenDerivation`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a regular local ℚ-algebra and a k-algebra, k a field of characteristic zero, with regular coordinates c (d of them) whose partial derivations ∂ᵢ kill k (`c.IsLinearOver k`). Let K = R/𝔪, and let σ : K → R̂ be a k-algebra map lifting K ≅ R̂/𝔪R̂. The file defines the Cohen isomorphism Φ = `IsLocalRing.cohenAlgEquivCoords` c σ : K⟦X₁, …, X_d⟧ ≃ₐ[k] R̂, with Φ(Xⱼ) = xⱼ and Φ(C a) = σ(a).

## Main results

- `IsLocalRing.adicCompletion_isLinearOver`: the completed derivations ∂̂ᵢ also kill k.
- `IsLocalRing.adicCompletion_pderiv_coefficientField`: if K is algebraic over k, then ∂̂ᵢ(σ a) = 0 for all a ∈ K. Applying the k-derivation ∂̂ᵢ to P(σ a) = 0, P the minimal polynomial of a, gives P′(σ a)·∂̂ᵢ(σ a) = 0, and P′(σ a) = σ(P′(a)) is a unit since P is separable.

From here on K is assumed algebraic over k.

- `IsLocalRing.cohenAlgEquivCoords_pderiv`: Φ(∂F/∂Xᵢ) = ∂̂ᵢ(Φ F). The conjugate Φ⁻¹∘∂̂ᵢ∘Φ is a K-derivation of K⟦X⟧ by the previous result, with value δᵢⱼ on Xⱼ, so it is ∂/∂Xᵢ because K-derivations of K⟦X⟧ are determined by their values on the variables (`mvPowerSeries_spansDerivations`).
- `IsLocalRing.D_map_cohenAlgEquivCoords`, `IsLocalRing.Dpow_map_cohenAlgEquivCoords`, `IsLocalRing.MC_map_cohenAlgEquivCoords`: Φ(D(J)) = D(Φ(J)), and likewise for Dʳ and MC, from generators of D and induction.
- `IsLocalRing.isMCInvariant_comap_cohenAlgEquivCoords`: if Î ⊆ R̂ is MC-invariant for m in the coordinates ĉ, then Φ⁻¹(Î) is MC-invariant for m in the standard coordinates.
- `IsLocalRing.isInvariantOnePlus_comap_cohenAlgEquivCoords`: if moreover MC(Î) ⊆ 𝔪_R̂, then g(Φ⁻¹Î) ⊆ Φ⁻¹Î for every K-automorphism g of the form 1 + Φ⁻¹(MC(Î)), by Proposition 94 (`isMCInvariant_iff_isInvariantOnePlus`).
- `IsLocalRing.map_comap_cohenAlgEquivCoords_eq_of_isOnePlus`: under the same hypotheses, g(Φ⁻¹Î) = Φ⁻¹Î, by `Ideal.map_eq_of_map_le`: in a Noetherian ring a ring automorphism e with e(J) ⊆ J has e(J) = J, since J ⊆ e⁻¹J ⊆ e⁻²J ⊆ ⋯ stabilizes.

`IsLocalRing.comap_maximalIdeal_ringEquiv` records that a ring isomorphism of local rings pulls back the maximal ideal to the maximal ideal.

## Watch for

The algebraicity of K over k is a hypothesis of every result after `adicCompletion_isLinearOver`; it holds for the residue field of a closed point. The invariance statements keep both hypotheses on Î (MC-invariance and MC(Î) ⊆ 𝔪_R̂).

## References

[Kol07, 53], [Kol07, Definition 91, (2)], [Kol07, Proposition 94], [Kol07, 95].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CohenDerivation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
