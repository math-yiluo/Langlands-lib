# Pulling back `L²([G])` along a periodic automorphism

For a reductive group `G` over a number field `F`, the Library's canonical
quotient `[G] = A_G G(F) \ G(𝔸_F)` (`CanonicalQuotient F G`) carries the
measure `canonicalMeasure F G` and the right regular representation
`canonicalL2RightAction F G hCST hG` on `L²([G])` (module
`Langlands.Global.AdelicRestrictionSplitCentreCanonical`). This module shows
that a continuous automorphism `θ` of `G(𝔸_F)` of finite order that preserves
`A_G G(F)` acts on `L²([G])` by a unitary operator `U`, `(U f)(x) = f(θ x)`,
which intertwines the representation composed with `θ` with the
representation itself, and it transports closed irreducible summands along
`U`. This is step 3 of the expected proof of Clozel 1991, Corollary 3.4,
recorded in `HarrisClozelInvolutionStabilityStatement.md`.

## The operator (namespace `Langlands.Global.RestrictionSplitCentre`)

Let `θ : G(𝔸_F) ≃ₜ* G(𝔸_F)` with `θ x ∈ A_G G(F) ↔ x ∈ A_G G(F)` for all `x`
(hypothesis `hθ`).

- `canonicalQuotientAutomorphism θ hθ : [G] ≃ₜ [G]` is the induced
  homeomorphism `A_G G(F) x ↦ A_G G(F) θ(x)` (`quotientAutomorphism`).
  `canonicalQuotientAutomorphism_rightTranslate` records that it carries
  right translation by `g` to right translation by `θ g`.
- `measurePreserving_canonicalQuotientAutomorphism`: if moreover
  `θ^[d] = id` for some `d ≠ 0`, the homeomorphism preserves
  `canonicalMeasure F G`. This is `periodicQuotientAutomorphismPreservation`
  (module `Langlands.Analysis.Local.PeriodicQuotientAutomorphism`) applied to
  the closed subgroup `A_G G(F)` and the compatible measure
  `canonicalMeasure` (`canonicalMeasure_isCompatible`). Its regularity
  hypothesis on the Haar measure of `A_G G(F)` holds because that subgroup is
  closed (`isClosed_canonicalRationalSubgroup`) in `G(𝔸_F)`, which is second
  countable and metrizable (module `Langlands.Global.AdelicGroupPolish`); so
  the subgroup is locally compact, σ-compact and pseudo-metrizable, and a
  locally finite measure on it is regular.
- `canonicalQuotientMeasurableEquiv` is the homeomorphism as a measurable
  equivalence (the quotient σ-algebra is Borel, `canonicalQuotient_borelSpace`).
- `canonicalL2Automorphism θ hθ hCST hG hd hper :
  Lp ℂ 2 (canonicalMeasure F G) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G)` is
  composition with this measure-preserving equivalence
  (`Lp.compMeasurePreservingₗᵢ`), with inverse composition with its inverse.
  `coeFn_canonicalL2Automorphism` gives `(U f)(q) = f(θ̄ q)` almost everywhere,
  `θ̄` the induced homeomorphism of `[G]`.
- `canonicalL2Automorphism_rightAction`:
  `U (R(θ g) f) = R(g) (U f)`, with `R = canonicalL2RightAction`. Both sides
  are composition with the same map of `[G]`, by
  `canonicalQuotientAutomorphism_rightTranslate`.

## Transport of summands (namespace `Langlands.Shimura.HarrisClozel`)

Let `ρ` be a representation of a group `Γ` on a normed complex space `H`,
`θ : Γ ≃* Γ` and `U : H ≃ₗᵢ[ℂ] H` with `U (ρ (θ g) f) = ρ g (U f)`.

- `Subrepresentation.mapIsometry θ U hU T` is the image `U(T)` of a
  subrepresentation `T`; it is invariant since `ρ g (U f) = U (ρ (θ g) f)`.
  `Subrepresentation.mem_mapIsometry` says `f ∈ U(T) ↔ U⁻¹ f ∈ T`, and
  `symm_intertwine` says `U⁻¹ (ρ g f) = ρ (θ g) (U⁻¹ f)`.
- `isClosedIrreducible_mapIsometry`: if `T` is closed irreducible
  (`IsClosedIrreducible`: nonzero, closed, no proper nonzero closed invariant
  subspace) then so is `U(T)`. Closedness: `U(T)` is the preimage of `T` under
  the continuous map `U⁻¹`. Irreducibility: a closed invariant `W ≤ U(T)` has
  closed invariant preimage `U⁻¹(W) ≤ T` (invariant under `ρ g` because
  `U⁻¹ ∘ ρ (θ⁻¹ g) = ρ g ∘ U⁻¹` on `W`), which is `0` or `T`, so `W` is `0` or
  `U(T)`.
- `mapIsometryEquiv θ U hU T` is the `Representation.Equiv` from
  `T ∘ θ` (the restriction of `ρ` to `T`, composed with `θ`) to `U(T)` given
  by `U`, and `isometry_mapIsometryEquiv` shows that it is an isometry.
