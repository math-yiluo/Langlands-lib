# Lifts to the algebraic closure of the separable generic closure

Module `Langlands.Correspondence.Laumon.NearbyGenericFibreLift`. It proves the first part of
`NearbyGenericFibreComparisonStatement` ([statement](NearbyGenericFibre.md)). It also proves the
facts about `Ω_a` and the map of geometric generic fibres that the invertibility of the
generic-fibre comparison ([`NearbyGenericFibreIso`](NearbyGenericFibreIso.md)) uses. The notation
is that of the statement's page: `K' = endField k`, `Ω_s = endGenericClosure k` and
`Ω_a = algebraicGenericClosure k = AlgebraicClosure Ω_s`.

## Results

- `isSepClosed_endGenericClosure k`: `Ω_s` is separably closed. `Ω_s` is the separable closure
  of `K'` in `SeparableClosure (LaurentSeries k)`, and Mathlib's
  `separableClosure.isSepClosure` makes it a separable closure of `K'`.
- Instances: `Ω_a` is torsion-free over `Ω_s` (as a module over a field) and is an algebraic
  closure of `Ω_s` (`IsAlgClosure`, from Mathlib's `AlgebraicClosure.isAlgClosed` and
  `AlgebraicClosure.isAlgebraic`). It is purely inseparable over `Ω_s`, by Mathlib's
  `Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed`, since `Ω_s` is separably closed. The
  `IsAlgClosure` instance is given explicitly because instance search does not find it within
  the default limits.
- `existsUnique_algebraicGenericClosure_lift σ`: for `σ ∈ Gal(Ω_s/K')` there is exactly one ring
  map `τ : Ω_a →+* Ω_a` with `τ ∘ (Ω_s ⟶ Ω_a) = (Ω_s ⟶ Ω_a) ∘ σ`. This is the first part of the
  statement. Existence: Mathlib's `IsAlgClosure.equivOfEquiv` extends the ring isomorphism `σ` of
  `Ω_s` to a ring isomorphism of algebraic closures, and
  `IsAlgClosure.equivOfEquiv_comp_algebraMap` says that it lifts `σ`. Uniqueness: two lifts agree
  on `Ω_s`. Since `Ω_a` is purely inseparable over `Ω_s`, Mathlib's
  `IsPurelyInseparable.injective_comp_algebraMap` says that ring maps out of `Ω_a` are determined
  by their restrictions to `Ω_s`.
- `isUniversalHomeomorphism_genericClosureInclusion k`: `Spec Ω_a ⟶ Spec Ω_s` is a universal
  homeomorphism. The weil-conjectures instance
  `Algebra.IsUniversalHomeomorphism.of_isPurelyInseparable` makes the purely inseparable field
  extension `Ω_s ⟶ Ω_a` a universal homeomorphism of rings, and
  `Algebra.IsUniversalHomeomorphism.isUniversalHomeomorphism` passes to `Spec`.
- `isPullback_algebraicGenericFibreMap ι f`: the map of geometric generic fibres
  `algebraicGenericFibreMap ι f` is the base change of `Spec Ω_a ⟶ Spec Ω_s` along the projection
  `traitNearbyGeneric ι f ⟶ Spec Ω_s`. The proof pastes pullback squares (`IsPullback.of_bot`):
  `algebraicNearbyGeneric ι f` is the pullback of `Spec Ω_a ⟶ Spec K^nr`, which factors through
  `Spec Ω_s ⟶ Spec K^nr` (`genericClosureInclusion_comp`), and the first component of the map is
  the identity (`algebraicGenericFibreMap_fst`).
- `isUniversalHomeomorphism_algebraicGenericFibreMap ι f`: hence `algebraicGenericFibreMap ι f`
  is a universal homeomorphism (weil-conjectures `IsUniversalHomeomorphism.of_isPullback`).
