# Base change of the vanishing-cycles triangles of two strict charts

Let `r : A₀ →+* A₁` be a ring map, `f : X ⟶ Spec A₀`, and
`ι₀ : A₀ →+* endStrictRing k`, `ι₁ : A₁ →+* endStrictRing k` with
`ι₁ ∘ r = ι₀`. Let `Λ` be a commutative condensed coefficient ring and `B` a
complex on `X`. The weak étaleness hypothesis
`StrictTraitGenericPointsWeaklyEtaleStatement` is assumed throughout.
`Langlands.Correspondence.Laumon.LocalFourierBaseChange` defines a base change
of the vanishing-cycles triangle of `B` from the strict chart along `ι₀` to
the strict chart of `chartBaseChangeMap r f` along `ι₁`
(`ChartBaseChangeExchange`). It is a morphism of triangles from the pullback
`L(strictChartBaseChangeSpecial)^*` of the first triangle to the second.
`IsChartBaseChangeExchange` asks that its first two components are the
comparisons `strictChartBaseChangeSpecialRestriction` and
`strictChartBaseChangeNearby` and that its third component is invertible.
This file constructs such a base change. Classically it is the base change
map of nearby cycles (SGA 7 II, Exposé XIII, (2.1.7.2), printed p. 101),
here along an isomorphism of strict charts, extended to the
vanishing-cycles triangle.

`Langlands.Correspondence.Laumon.StrictChartBaseChangeCone` gives the
morphism `strictChartBaseChangeConeTriangle` of the specialization cone
triangles of the two strict charts. Its third component is an isomorphism
(`isIso_strictChartBaseChangeConeTriangle_hom₃`).

- `strictChartBaseChangeVanishing` is the comparison of vanishing cycles: the
  third component of `strictChartBaseChangeConeTriangle`, carried by
  `FunctorialCone.transportHom` from the third vertices of the
  specialization cones `chartSpecializationCone` to the chosen vanishing
  cycles. The instance `isIso_strictChartBaseChangeVanishing` says that it
  is an isomorphism: the transported map is a composite of an isomorphism,
  the third component and the inverse of an isomorphism.
- `strictChartBaseChangeConeTriangle_hom₃` writes the third component of the
  cone morphism as `FunctorialCone.exchangeAct₂` of the exchange
  `strictChartBaseChangeExchange` and the identification of the strict
  inputs, by `FunctorialCone.exchangeTriangle₂_hom₃` of
  `Langlands.CategoryTheory.FunctorialConeExchangeChange`.
  `strictChartBaseChangeInputIso_hom_eq` identifies that identification, by
  `rfl`, with the pullback square comparison of the input square.
- `strictChartBaseChangeVanishing_naturality`: the comparison of vanishing
  cycles is natural in `B`. For `g : B ⟶ B'` it intertwines the maps of
  vanishing cycles that the specialization cones of the two strict charts
  transport from `g`. The proof is `FunctorialCone.transportHom_naturality`.
  Its hypothesis is the naturality of the third component, which follows
  from `strictChartBaseChangeConeTriangle_hom₃` and
  `FunctorialCone.exchangeAct₂_naturality`.
- `exists_chartBaseChangeExchange`: a morphism of triangles `t` with
  `IsChartBaseChangeExchange` and third component
  `strictChartBaseChangeVanishing` exists. The proof applies
  `FunctorialCone.exists_mapTriangle_hom_transportHom` to the cone
  morphism. The first two components come from
  `strictChartBaseChangeConeTriangle_hom₁` and
  `strictChartBaseChangeConeTriangle_hom₂`; invertibility comes from
  `isIso_strictChartBaseChangeVanishing`.
- `chartBaseChangeExchange` is the chosen such morphism.
  `isChartBaseChangeExchange_chartBaseChangeExchange` and
  `chartBaseChangeExchange_hom₃` record its two properties.
