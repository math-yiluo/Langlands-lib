# Acyclicity on the finite Fourier chart from the specialization of constant families

The module `Langlands.Correspondence.Laumon.FiniteFourierChartAcyclicityReduction` proves
`FiniteFourierChartAcyclicityReductionStatement` of
`Langlands.Correspondence.Laumon.FiniteFourierChartReductionStatement` as the theorem
`finiteFourierChartAcyclicityReduction`: `AffineLineConstantFamilySpecializationStatement`
implies `FiniteFourierChartAcyclicityStatement` of
`Langlands.Correspondence.Laumon.KernelAcyclicity`.
The module proves the implication only; it does not prove the premise.

## Notation

`k` is a finite field, `ℓ ≠ char k` a prime, `Λ = ℚ̄_ℓ`, `ψ` an additive character of `k`, `κ` a
finite field with a `k`-algebra structure and `a ∈ κ`. `A` is the source affine line, `A'` the
target affine line, `D ⊇ A` the projective line (`fourierProjectionCompactification k`, with
open immersion `c.i : A × A' ⟶ D × A'` over `A'`), and `S_a = Spec (endRing κ)` with the map
`finiteFourierTargetTrait k κ a : S_a ⟶ A'`. The finite chart is `(D × A') ×_{A'} S_a ⟶ S_a`;
its kernel `finiteFourierChartKernel ℓ ψ a K` is the pullback of the shifted kernel
`B_K[1]`, where `B_K = (fourierKernelZeroExtension k ℓ ψ).obj K` is the extension by zero along
`c.i` of `pr₁^*K ⊗ Lψ(xx')` (`arithmeticFourierKernel k ℓ ψ`).

## Geometry of the affine part

- `finiteFourierAffineChart k a` is `X₁ = (A × A') ×_{A'} S_a`, and
  `finiteFourierAffineChartMap k a : X₁ ⟶ (D × A') ×_{A'} S_a` the map induced by `c.i`. It
  commutes with the projections to `S_a` (`finiteFourierAffineChartMap_snd`) and lies over
  `c.i` (`finiteFourierAffineChartMap_fst`).
- `isPullback_finiteFourierAffineChartMap`: this map and `c.i` form a Cartesian square with the
  first projections (by `isPullback_pullbackMap_fst`), so the map is an open immersion, as a base
  change of `c.i` (the `IsOpenImmersion` instance).
- `finiteFourierAffineSpecialOpen_eq`: the open `finiteFourierAffineSpecialOpen k a` (the
  preimage of the range of `c.i` in the geometric special fibre of the finite chart) is the range
  of the special-fibre map of the strict charts induced by the open immersion. The proof composes
  three instances of `opensRange_eq_preimage_of_isPullback`: for the Cartesian square of the
  special fibres (`isPullback_strictChartSpecialMap`), for that of the strict charts
  (`isPullback_strictChartMap`) and for `isPullback_finiteFourierAffineChartMap`.
- `isPullback_finiteFourierAffineChart`: `X₁`, with the projection `g : X₁ ⟶ A × A' ⟶ A` and the
  projection `f₁ : X₁ ⟶ S_a`, is the base change of `A ⟶ Spec k` along the map
  `S_a ⟶ Spec k` given by `k → κ → endRing κ`. The proof pastes the defining square of `X₁` with
  the Cartesian square `A × A' = A ×_k A'`; the composite `S_a ⟶ A' ⟶ Spec k` is the stated
  map, because the polynomial evaluation defining `finiteFourierTargetTrait` restricts to
  `k → κ → endRing κ` on constants (`affineLine.isoSpecPolynomial_inv_over`).

## The kernel on the affine part

- `finiteFourierKernelRestrictionIso ℓ ψ K`: the derived pullback of `B_K` along `c.i` is
  isomorphic to `L(pr₁)^*K ⊗ Lψ(xx')`. It is the inverse of the unit of the adjunction between
  extension by zero along the open immersion `c.i` and restriction to it, on bounded
  constructible complexes; that unit is an isomorphism
  (`isIso_boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction_unit`).
- `isIso_chartSpecialization_finiteFourierAffineChart`: under
  `AffineLineConstantFamilySpecializationStatement`, the specialization map of the chart `f₁`
  is an isomorphism for the pullback of `Lg^*K` to the strict chart of `X₁`. This is the premise
  applied to the Cartesian square `isPullback_finiteFourierAffineChart` and `K`; the source
  line `A` is the affine line `affineLine k` of the premise.

## The proof of `finiteFourierChartAcyclicityReduction`

Let `u` be the open immersion `finiteFourierAffineChartMap k a`, `pr` the projection of the
strict chart `X₁^nr` of `f₁` to `X₁`, `m : X₁^nr ⟶ A × A'` the composite of `pr` with the
projection of `X₁`, `Y` the pullback of `Lg^*K` to `X₁^nr` and `W'` the pullback of
`Lψ(xx')` along `m`.

1. By `isZero_upperStar_vanishingCycles_iff` (in
   `Langlands.Correspondence.Laumon.ChartSpecializationRestriction`) and
   `finiteFourierAffineSpecialOpen_eq`, the restriction of the vanishing cycles of the finite
   chart to `finiteFourierAffineSpecialOpen k a` is zero if and only if the specialization map of
   `f₁` for `Lu^*` of the chart kernel is an isomorphism.
2. The specialization map of `f₁` is an isomorphism for `Y`
   (`isIso_chartSpecialization_finiteFourierAffineChart`), and `W'` is dualizable
   (`isDualizable_upperStar_arithmeticFourierKernel`). Hence it is an isomorphism for `Y ⊗ W'`
   (`isIso_chartSpecialization_tensor`) and for `(Y ⊗ W')[1]`
   (`isIso_chartSpecialization_shift`), both in
   `Langlands.Correspondence.Laumon.ChartSpecializationTwist`.
3. The pullback to `X₁^nr` of `Lu^*` of the chart kernel is isomorphic to `(Y ⊗ W')[1]`. The
   isomorphism composes the composition isomorphisms of derived pullbacks along
   `u ≫ (projection to D × A') = (projection to A × A') ≫ c.i` and along `pr`, the commutation of
   the derived pullbacks along `c.i` and `m` with the shift by one, the derived pullback along
   `m` of `finiteFourierKernelRestrictionIso`, the inverse of the monoidal structure isomorphism
   of the derived pullback along `m`, and on the first tensor factor the composition
   isomorphisms for `m ≫ pr₁ = pr ≫ g`.
4. Since the invertibility of the specialization map depends only on the isomorphism class of the
   complex (`isIso_chartSpecialization_iff_of_iso`), steps 2 and 3 give the condition of step 1.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), Proposition (2.3.2.1)(i), printed p. 160. Its proof is that
`L(x.x')` is lisse on `A × A'`, so that (i) follows from SGA 4½, *Th. finitude*, Cor. 2.16. The
module carries out this argument with `AffineLineConstantFamilySpecializationStatement` in
place of Cor. 2.16.
