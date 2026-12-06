# Sections on the geometric generic fibre of the identity chart at `∞'`

The module `Langlands.Correspondence.Laumon.InfiniteFourierGenericSectionsHom` contains
auxiliary identifications used to compute the generic monodromy at `∞'` of the
`ℓ`-adic Fourier transform through the nearby cycles of the compactified transform on
the identity trait (SGA 7 XIII (2.1.4); Laumon 1987, (2.3.3.1)). It states no result of
the literature by itself. All groups are written in the language of the module
`Langlands.Correspondence.Laumon.SchemeSectionsHom`: `Hⁿ(Y, P)` is the group of morphisms
`Lπ^*(Λ[-n]) ⟶ P` out of `schemeSectionsUnit Λ Y n`. The arithmetic actions are written
with the transport of the module `Langlands.Correspondence.Laumon.SchemeSectionsTransport`:
for an endomorphism `s` of `Y` over the base, `schemeSectionsTransport Λ s h n` restricts
along `s` and composes with the composition isomorphism.

## Identity chart

Let `ι₀ = endStrictRingHom k` and let `f₀` be the identity of the end trait
`Spec(endRing k)`, with nearby-cycles model `M₀ = traitNearbyModel ι₀ f₀`: its geometric
generic fibre `𝒳_η̄`, with `ε : 𝒳_η̄ ⟶ X^nr`, and the projection
`π = strictChartProjection ι₀ f₀ : X^nr ⟶ Spec(endRing k)`. The Library isomorphism
`d₀ = finiteFourierTargetGenericFibreIso k : 𝒳_η̄ ≅ Spec Ω_s`, with `Ω_s` the separable
closure `endGenericClosure k`, and the geometric generic point
`j = fourierStrictGenericPoint k` of the strict trait relate the two descriptions of the
geometric generic fibre.

- `strictChartProjection_identity`: `π` is the comparison
  `finiteFourierTargetChartIso k` followed by the structure map of the strict trait
  (the pullback square defining the chart).
- `finiteFourierTargetGenericFibreIso_inv_comp`,
  `finiteFourierTargetGenericFibreIso_inv_comp_target`: `d₀⁻¹ ≫ ε ≫ π` is `j` followed
  by the structure map, and, for `b : Spec(endRing k) ⟶ X₀`,
  `d₀⁻¹ ≫ (ε ≫ π) ≫ b = j ≫ fourierStrictTargetMap b`. These follow from the Library
  lemma `finiteFourierTargetGenericFibreIso_comp`.
- `finiteFourierTargetGenericFibreIso_hom_galois`,
  `finiteFourierTargetGenericFibreIso_inv_galois`: for `σ` in the Galois group of
  `Ω_s` over `endField k`, `d₀` carries the automorphism `g_σ` of `𝒳_η̄`
  (`(traitNearbyModelGalois f₀ σ _).generic`) to `Spec σ`, and `d₀⁻¹` carries `Spec σ`
  to `g_σ`. The first is the defining property of the lift into the pullback.
- `fourierStrictGenericPoint_galois_target`, `traitNearbyGenericGalois_projection`,
  `traitNearbyGenericGalois_target`: `Spec σ` lies over `X₀` through
  `j ≫ fourierStrictTargetMap b`. The automorphism `g_σ` fixes the composite
  `ε ≫ π : 𝒳_η̄ ⟶ Spec(endRing k)`, where `π` is the projection from `X^nr`, and hence
  also its composite with `b` to `X₀`. The map `ε` itself is not fixed but equivariant:
  `g_σ ≫ ε = ε ≫ strictChartGalois σ` (the square `commSq_ε` of the Galois model
  morphism), and `strictChartGalois σ` lies over `Spec(endRing k)`
  (`strictChartGalois_projection`). A lift of the residue Frobenius moves the unramified
  constants, so `strictChartGalois σ` is in general not the identity of `X^nr`.
- `genericToStrictGenericHom Λ b C n`: for a complex `C` on `X₀`, the map from
  morphisms `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on `𝒳_η̄`, where `B = Lb^* C` and
  `B^nr = strictChartPullback Λ ι₀ f₀ B`, to morphisms
  `Lπ^*(Λ[-n]) ⟶ L(j ≫ g)^* C` on `Spec Ω_s`, with `g = fourierStrictTargetMap b`.
  It composes with the comparisons `Lε^* Lπ^* B ≅ L(ε ≫ π)^* B` and
  `L(ε ≫ π)^* Lb^* C ≅ L((ε ≫ π) ≫ b)^* C` (`leftDerivedUpperStarCompOfEq`), then
  transports along `d₀⁻¹`.
- `bijective_genericToStrictGenericHom`: this map is bijective, because transport along
  an isomorphism is bijective (`bijective_schemeSectionsTransport_of_isIso`) and
  composition with an isomorphism is bijective.
- `genericToStrictGenericHom_action` (equivariance): the map carries the action
  `w ↦ (w restricted along g_σ) ≫ traitNearbyGenericTransport Λ f₀ B σ _` on `𝒳_η̄`
  (the transport used by `nearbyCyclesAction` in the module
  `Langlands.Correspondence.Laumon.TraitNearbySectionsHom`) to the action
  `schemeSectionsTransport Λ (Spec σ) _ n` of `Spec σ` on `Spec Ω_s` over `X₀`. The
  proof chains three lemmas of the transport module: the pullback-comparison form of
  the action on `L(ε ≫ π)^* B` (`schemeSectionsTransport_pullbackSquareComparison`
  with the square `ε ∘ g_σ = s_σ ∘ ε`), base change along `b`
  (`schemeSectionsTransport_comp_compOfEq`), and transport along `d₀⁻¹`, which
  intertwines `g_σ` and `Spec σ` (`schemeSectionsTransport_comm`).

## Fourier transform at `∞'`

Let `k` be finite, `ℓ` a prime different from its characteristic, `Λ` the coefficient
ring `Profinite.padicAlgClRingObj ℓ`, `ψ` an additive character and `K` a bounded
constructible complex on the affine line. Let `C` be the compactified Fourier transform
`(compactifiedArithmeticFourier ℓ ψ).obj K` on `D'`, `M` the affine transform
`(boundedConstructibleArithmeticFourier k ℓ ψ).obj K` on `A'`,
`g = fourierStrictTargetMap (infiniteFourierTargetTrait k)` the strict trait at `∞'`
mapped to `D'`, and `γ = infiniteFourierGenericToLine k : Spec Ω_s ⟶ A'` the geometric
generic point at `∞'`. The Library isomorphism
`e = infiniteFourierGenericRestrictionIso ℓ ψ K : Lj^* Lg^* C ≅ Lγ^* M` identifies the
restriction of the compactified transform to the geometric generic point of the trait
with the restriction of the affine transform.

- `strictGenericToFourierHom ℓ ψ K n`: the map
  `u ↦ (u ≫ (L(j ≫ g)^* C ≅ Lj^* Lg^* C)) ≫ e` from morphisms
  `Lπ^*(Λ[-n]) ⟶ L(j ≫ g)^* C` to morphisms `Lπ^*(Λ[-n]) ⟶ Lγ^* M` on `Spec Ω_s`.
- `bijective_strictGenericToFourierHom`: composition with two isomorphisms is bijective.
- `strictGenericToFourierHom_action` (equivariance): the map carries the action of
  `Spec σ` over `D'` (through `j ≫ g`) to the action of `Spec σ` over `A'` (through
  `γ`, using `infiniteFourierGenericToLine_galois`). This is the Library theorem
  `isInfiniteFourierGenericRestrictionEquivariant`, which states the compatibility of `e`
  with the pullback comparison of the square `j ∘ Spec σ = σ̃ ∘ j`, applied through
  `schemeSectionsTransport_comp_of_pullbackSquareComparison`.

## Proof technique

The equalities are explicit chains of `Eq.trans`, `congrArg` and `Category.assoc`
instances. The final conversions between the Library's elaborated statements and the
statements here differ only in nested proof terms and instance paths; they are closed
with `exact_opaque` (module `Langlands.Tactic.ExactOpaque`), which lets the kernel check
the conversion with the pullback comparison, the derived adjunction, the composition
isomorphisms, the two Fourier transforms and the generic restriction isomorphism kept
opaque.
