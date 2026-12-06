# Factorization of the finite Fourier comparison

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesFactorization`, namespace
`Langlands.Henniart.Laumon`. It imports `DerivedBaseChangePasting` and
`FourierFiniteCyclesReductionStatement` (both in `Langlands.Correspondence.Laumon`) and the
tactic module `Langlands.Tactic.OpaqueElaboration`.

The comparison `finiteFourierTargetComparison ℓ ψ a K` of
`Langlands.Correspondence.Laumon.FourierFiniteCycles` is defined on the identity chart of the
henselian trait `S_a`. It runs through the strict target `S^nr` and the trait restriction map of
the transform. This module rewrites it as a map of complexes on `S_a`, pulled back along the
strict chart projection, followed by the base change map of the strict chart projection square.
In this form, the arithmetic Galois action and naturality act on the first factor through the
properties of a system of vanishing-cycles maps. They act on the second factor through the
natural proper exchange of `Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchange`.

## Notation

`Λ` is first an arbitrary commutative condensed coefficient ring. Then it is
`Profinite.padicAlgClRingObj ℓ` for a prime `ℓ` different from the characteristic of the finite
field `k`. `ψ` is an additive character of `k`, `κ` a field over `k`, `a : κ`, and `K` a bounded
constructible complex on the source line `A`. `p : D × A' → A'` is `finiteFourierProjection k`,
`b : S_a → A'` the trait `finiteFourierTargetTrait k κ a` and `π` its arithmetic model
`fourierTraitProjection p b`. `B_K[1]` is `finiteFourierShiftedKernel ℓ ψ K`, and the chart kernel
`finiteFourierChartKernel ℓ ψ a K` is its pullback to `(D × A') ×_{A'} S_a`. `d` is the strict
chart projection of the identity chart of `S_a`, and `c = finiteFourierChartMap k a`.

## Definitions

- `finiteFourierPushforwardHom ℓ ψ K : K' ⟶ Rp_*(B_K[1])`. The realization of the transform
  `K' = FTψ(K)` as the shifted direct image of the extended kernel, followed by the commutation
  of `Rp_*` with the shift. The realization is the shift commutation of the inclusion of bounded
  constructible complexes, followed by the shift of the compatibility of bounded constructible
  and ambient direct images
  (`boundedConstructibleLowerStarOfIsProperCompatibility`). This is the map that
  `finiteFourierTraitRestrictionMap` restricts to `S^nr` before its base change map.
- `finiteFourierArithmeticComparison ℓ ψ a K : K'|_{S_a} ⟶ Rπ_*(B_K[1]|_{(D × A') ×_{A'} S_a})`.
  The restriction of `finiteFourierPushforwardHom` to `S_a`, followed by the base change map of
  the Cartesian square `IsPullback.of_hasPullback p b`.

## Statements

- `comparison_eq_map_comp_baseChange`. Arbitrary schemes, any `Λ`. Take a square `s₁` of `p`
  along `g`, a square `s₂` of `p'` along `d` and a square `s` of `p` along `b` with top edge
  `u₂ ≫ u₁`. Suppose `c ≫ e = q` and `e ≫ b = d ≫ g`. Let `m : M ⟶ Rp_* K` be a map. Then the
  composite of the pullback compositors, `Le^*` of `Lb^*(m)` followed by the base change map of
  `s`, the base change map `closedBaseChange` of the factorization `c ≫ e = q` and `Rc_*` of the
  compositor of `u₂ ≫ u₁` equals `Ld^*` of `Lg^*(m) ≫ (base change of s₁)`, followed by the base
  change map of `s₂`.
- `CategoryTheory.eq_comp_of_eq_comp_of_eq`. In any category, `f = a ≫ b` and `b = b'` give `f = a ≫ b'`.
- `comp_map_comp_eq_of_eq`. A formal identity for functors `Fb : A ⥤ B`, `Fe : B ⥤ C`: an
  equation `i₁ ≫ i₂ ≫ Fe.map (Fb.map (x ≫ y) ≫ β) ≫ cbc ≫ z = r` and an expression
  `cbc = Fe.map E ≫ Fe.map Ri ≫ ε` give the equation with `Fb.map (x ≫ y)` split and `cbc`
  replaced by its expression.
- `finiteFourierTargetComparison_eq`. `finiteFourierTargetComparison ℓ ψ a K` equals
  `Ld^*(finiteFourierArithmeticComparison ℓ ψ a K)`, followed by the base change map of
  `strictChartProjectionSquare` at the pullback of `B_K[1]` along the first projection of
  `IsPullback.of_hasPullback p b`.
- `finiteFourierTargetComparison_eq_chartKernel`. The same equation with the base change map
  taken at the chart kernel `finiteFourierChartKernel ℓ ψ a K`, which is that pullback by
  definition.

## Proofs

`comparison_eq_map_comp_baseChange`. `baseChangeMap_app_through_factorization` (module
`DerivedBaseChangePasting`) is the case `m = 𝟙`. Naturality of the two pullback compositors
at `m` moves `Lg^*(m)` across them.

`CategoryTheory.eq_comp_of_eq_comp_of_eq` and `comp_map_comp_eq_of_eq`. Substitution, and
`Functor.map_comp` with associativity.

`finiteFourierTargetComparison_eq`. Apply `comparison_eq_map_comp_baseChange` to the squares
`IsPullback.of_hasPullback p b`, `strictChartProjectionSquare` and
`fourierStrictRestrictionSquare p b`, with `strictChartMap_structure` and
`finiteFourierTargetChart_comp`, at `B_K[1]` and `m = finiteFourierPushforwardHom ℓ ψ K`.
`closedBaseChange_app_eq_compositor_counit` (module `DerivedBaseChangePasting`) writes
`closedBaseChange` as `Le^*` of the `eqToHom`, `Le^*` of the inverse direct-image compositor
and the counit of `Le^* ⊣ Re_*`;
these are the corresponding factors of `finiteFourierTargetComparison`, whose trait
restriction factor is `L(·)^*` of `finiteFourierPushforwardHom` followed by a base change map.
The two equations are combined by `comp_map_comp_eq_of_eq`. The final step is checked by the
tactic `exact_opaque_unfolding` (module `Langlands.Tactic.OpaqueElaboration`): it unfolds the
definitions of the comparison, the trait restriction map, the push-forward realization, the
arithmetic comparison, the strict chart pullback, the target complex and the chart kernel, and
holds the left and right derived functors opaque, so that the kernel does not unfold the derived
functors when it compares the two sides.

`finiteFourierTargetComparison_eq_chartKernel`. `CategoryTheory.eq_comp_of_eq_comp_of_eq` with the equality
of the two components of the base change map, obtained by `natTrans_app_heq_of_eq` (module
`DerivedPullbackCoherence`) from the definitional equality of the two objects.
