# Comparison of holomorphic uniformizations with a complex exponential

This module compares two kinds of maps from complex vector spaces onto the complex points
`ComplexPoints A` of an abelian scheme `A` over `Spec ℂ`:

- a complex exponential `E : ComplexExponential A`;
- a holomorphic uniformization `ψ : (Fin d → ℂ) →+ ComplexPoints A`.

It also shows that algebraic homomorphisms are determined by their Lie differentials in
the coordinates of a `ComplexExponentialSystem`.

## Discreteness and tangent vectors

- `eq_zero_of_forall_real_smul_mem`: let `Λ` be a discrete `ℤ`-submodule of a real
  topological vector space. If `t • v ∈ Λ` for every real `t`, then `v = 0`. The proof
  uses the points `(1/(n+1)) • v`, which tend to `0` and must eventually equal `0`.
- `complexTangentValue_injective`: a tangent vector at the identity is determined by its
  values `complexTangentValue` on all local sections near the identity. The proof uses
  `tangentSpaceAtPointDerivationEquiv`, which identifies tangent vectors with derivations
  of the stalk, and the fact that every element of the stalk is a germ
  (`TopCat.Presheaf.exists_germ_eq`).

## The lift through the exponential

Let `E : ComplexExponential A` and let `ψ : (Fin d → ℂ) →+ ComplexPoints A` be continuous
for `complexPointTopology A`.

- `ComplexExponential.fderiv_localValue_apply`: on a vector `w`, the complex derivative
  at `0` of `y ↦ complexLocalValue A (E.exp y) U a` is the algebraic tangent value of
  `E.coordinates w`. The function is differentiable at `0` by the `analyticAt` field.
  The value of the derivative comes from the `derivative` field along the complex line
  through `w` and uniqueness of derivatives.
- `ComplexExponential.isCoveringMap`: `E.exp` is a covering map. The proof applies
  Mathlib's `IsQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom` to
  the quotient map `E.exp` and its discrete kernel. `countable_periodLattice` holds
  because a discrete subspace of a second-countable space is countable.
- `ComplexExponential.lift`: the unique continuous map `F` with `F 0 = 0` and
  `E.exp ∘ F = ψ`. It comes from `IsCoveringMap.existsUnique_continuousMap_lifts`; the
  space `Fin d → ℂ` is simply connected and locally path connected. The lemmas
  `lift_zero` and `exp_lift` record its defining properties.
- `lift_add`: for fixed `y`, the map `x ↦ F (x + y) - F x - F y` is continuous with values
  in the discrete kernel, so it is constant on the connected space `Fin d → ℂ` and
  vanishes at `0`. Hence `F` is additive, and `liftRealLinear` is `F` as a continuous real
  linear map (`AddMonoidHom.toRealLinearMap`).

## Complex linearity and the lattice isomorphism

Assume further that `y ↦ complexLocalValue A (ψ y) U a` is complex analytic at `0`
whenever `ψ 0` lies in `U`.

- `lift_I_smul`: `F (i • v) = i • F v`. The composite `y ↦ complexLocalValue A (ψ y) U a`
  equals `(y ↦ complexLocalValue A (E.exp y) U a) ∘ F`. Its real derivative at `0` is
  therefore both the restriction of a complex linear map and the complex derivative of
  the exponential side composed with `F`. Evaluating at `i • v` and at `v` gives equal
  tangent values for `F (i • v)` and `i • F v` on every local section.
  `complexTangentValue_injective` and injectivity of `E.coordinates` conclude.
- `liftLinear`: `F` as a complex linear map. Write `z • w = re z • w + im z • (i • w)`.
- `liftLinear_injective`: assume `ψ x = 0 ↔ x ∈ Λ` with `Λ` discrete. If `F v = 0`, then
  `ψ (t • v) = E.exp (t • F v) = 0`, so `t • v ∈ Λ` for every real `t`, and `v = 0`.
- `liftLinear_surjective`: assume `ψ` is surjective. Every `w` differs from some `F x` by
  a period, because `E.exp w = ψ x = E.exp (F x)`. So the quotient by the range of `F` is
  the image of the countable period lattice. A nonzero complex vector space is
  uncountable (`not_countable_complex`), so the range is everything.
- `liftLinear_map_eq`: `F` maps `Λ` onto `E.periodLattice`.
- `uniformizationEquiv`: `F` as a complex linear isomorphism
  `(Fin d → ℂ) ≃ₗ[ℂ] (Fin E.dimension → ℂ)`. It satisfies
  `E.exp (uniformizationEquiv … x) = ψ x` (`exp_uniformizationEquiv`) and carries `Λ` onto
  the period lattice (`map_uniformizationEquiv`).

## Homomorphisms and Lie differentials

- `complexPointMap_injective`: two homomorphisms `A ⟶ B` with the same map on complex
  points are equal. The underlying scheme of `A` is reduced (it is smooth over a field,
  `isReduced_of_smooth_over_field`) and locally of finite type, and `B` is separated, so
  `Langlands.GroupScheme.hom_ext_rationalPoints` applies over the algebraically closed
  field `ℂ`.
- `ComplexExponentialSystem.coordinateDifferential_eq_of_exp`: suppose a homomorphism `g`
  satisfies `complexPointMap g (exp_A x) = exp_B (f x)` for a complex linear map `f`.
  Then `f` equals `u.coordinateDifferential g`. By naturality of the system, `f - dg`
  takes values in the period lattice of `B`, and `eq_zero_of_forall_real_smul_mem`
  applies on each real line.
- `ComplexExponentialSystem.eq_of_coordinateDifferential_eq`: homomorphisms with equal
  Lie differentials agree on complex points, by naturality and surjectivity of `exp_A`,
  hence are equal.

## Provenance (derived)

The lift and the discreteness arguments follow the proof of Proposition 6.5 in J. S.
Milne, *Introduction to Shimura Varieties*, printed p. 318 (PDF p. 330), in the
proceedings volume `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`): lifting to the
universal covers, and constancy of continuous maps into a discrete lattice. Milne shows
linearity of a holomorphic lift with a power-series argument. Here the lift is real
linear by additivity and continuity. It is complex linear because both maps are
compared with the algebraic tangent space through the `derivative` field of
`ComplexExponential`.
