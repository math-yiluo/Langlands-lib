# Third components of proper exchange along maps of arithmetic charts

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesExchangeThird`, namespace
`Langlands.Henniart.Laumon`. It imports `FourierFiniteCyclesComparison`,
`FourierFiniteCyclesExchangeIso` and `VanishingCyclesNaturalProperExchange` (all in
`Langlands.Correspondence.Laumon`), the tactic module `Langlands.Tactic.ExactModProofsReducible`
and `Lean.Meta.Tactic.Delta`.

## Statements

- `isIso_of_isProperExchangeThird_traitNearbyModelMap`. Let `v : X₁ ⟶ X₂` be a map of arithmetic
  charts over `Spec A` with `v ≫ f₂ = f₁`, for a ring map `ι : A → R^nr` into a strict
  henselization. Assume the strict chart structures are quasi-compact and locally of finite
  type and the strict chart map is proper. Let `B` be a bounded constructible complex with
  coefficients `ℚ̄_ℓ` (`Profinite.padicAlgClRingObj ℓ`) on the strict chart of `f₁`. Then every
  third component `t` of a proper exchange (`IsVanishingCyclesProperExchange`) of the
  vanishing-cycles triangles along `traitNearbyModelMap ι v hv` at `B` is an isomorphism.
- `isFiniteFourierExchangeThird_iff`. For the strict finite Fourier chart `π` over the identity
  chart `f₀` of the trait `S_a`, the predicate `IsFiniteFourierExchangeThird ℓ ψ a K t` is
  equivalent to the existence of a proper exchange `θ` along `traitNearbyModelMap` at the strict
  pullback of the chart kernel with third component `t`.
- `isIso_of_isFiniteFourierExchangeThird`. A third component satisfying
  `IsFiniteFourierExchangeThird ℓ ψ a K` is an isomorphism. This is the invertibility used for
  clause 3 of `IsFiniteFourierStalkComparison`.

This applies Deligne's proper exchange of nearby cycles (SGA 7 XIII, (2.1.7.1)) and its
special-fibre counterpart to the first two vertices of the vanishing-cycles triangles; the third
vertex follows by the triangle.

## Proofs

`isIso_of_isProperExchangeThird_traitNearbyModelMap`.
`isIso_of_exists_isVanishingCyclesProperExchange_padicAlgCl` (module
`FourierFiniteCyclesExchangeIso`) with the Cartesian special and geometric generic squares of
`traitNearbyModelMap` (`isPullback_traitNearbyModelMap_special` and
`isPullback_traitNearbyModelMap_geometricGeneric`, module `FourierFiniteCyclesGeometry`).

`isFiniteFourierExchangeThird_iff`. The two sides are the same proposition after unfolding the
chart aliases (`IsFiniteFourierExchangeThird`, `finiteFourierChartModelMap`,
`finiteFourierChartMap`, `finiteFourierChartSpecialMap`, `FiniteFourierExchangeThird`,
`VanishingCyclesExchangeThird`, `finiteFourierChartVanishingCycles`, `vanishingCycles` and `Ab`),
up to proofs. A local tactic `exact_exchange` unfolds these definitions in both propositions,
abstracts the differing proofs into an auxiliary motive (`rebuildReducible` from
`Langlands.Tactic.ExactModProofsReducible`) and closes the goal with `Eq.mp` of a reflexivity
between the two applications of the motive, which the kernel checks.

`isIso_of_isFiniteFourierExchangeThird`. The strict chart structure of the identity chart is an
isomorphism (`isIso_strictChartStructure_id`), so its structure map is quasi-compact and locally
of finite type; the strict chart map of `π` is proper. The first statement at the strict kernel,
which is bounded constructible (`boundedConstructible_finiteFourierStrictKernel`, module
`FourierFiniteCyclesComparison`), is transferred to the goal by `exact_exchange`.
