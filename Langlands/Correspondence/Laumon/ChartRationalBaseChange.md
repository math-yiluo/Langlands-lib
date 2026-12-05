# Rational base change of vanishing cycles for the systems of specialization cones

Let `f : X ⟶ Spec A` be a chart and `ι : A →+* endStrictRing k`. The weak
étaleness hypothesis `StrictTraitGenericPointsWeaklyEtaleStatement` is
assumed. The specialization cones `chartSpecializationCone` of the strict
chart choose third vertices, the vanishing cycles. A map `g` of complexes on
the strict chart then gives a *transported* map `Φ(g)` of vanishing cycles
(`FunctorialCone.transportMap`). An element `σ` of the arithmetic Galois group
fixing `ι` gives a transported action (`FunctorialCone.transportHom` of the
third component of `chartActTriangle`).

`exists_isSystem_chartCone`: there is a compatible system
`S : VanishingCyclesMaps ι f` (`S.IsSystem`) whose maps are the transported
maps and whose actions are the transported actions, for every commutative
condensed coefficient ring `Λ`. The system is built from `chartConeSystem`
with the coefficient maps `chartConeCoefficient`. Its maps are functorial,
equivariant and compatible with coefficients
(`VanishingCyclesConeSystem.toMaps_isFunctorial`, `toMaps_isEquivariant` with
`chartConeSystem_isEquivariant`, and `toMaps_isCoefficientCompatible` with
`chartConeSystem_isCoefficientCompatible`). Its generic comparison is replaced
by the third component of a morphism from the vanishing-cycles triangle to its
algebraic model (`exists_chartVanishingTriangle_hom_algebraic`). That
morphism has first component the identity and second component
`nearbyGenericFibreComparison`, as given by `nearbyGenericFibreComparison_spec`.
Compatibility with the generic fibre then follows from
`VanishingCyclesMaps.isGenericCompatible_of`. The maps and actions are
unchanged, so the last two clauses hold by `rfl`.

The second part works with a chart `f : X ⟶ Spec (endRing k)` over the end
trait and a change `r : endRing k →+* A₁`, `ι₁ : A₁ →+* endStrictRing k` with
`ι₁ ∘ r = endStrictRingHom k`. It also uses families `B` on `X` and `B₁` on
the changed chart indexed by a category `I`, a natural isomorphism
`κ : B ⋙ L(b^*) ≅ B₁` and systems `S₀`, `S₁` on the two charts. Let `x₀` be
a rational point of the special fibre and `x₁` a geometric point over its
lift `rationalStrictChartPoint x₀ hx₀`. These lemmas give the clauses of
`IsChartRationalBaseChange` of
`Langlands.Correspondence.Laumon.LocalFourierBaseChange` for the comparison
`chartBaseChangeTransformMap` of stalk complexes.

- `isIso_chartRationalBaseChange`: if the base changes `t i` of the
  vanishing-cycles triangles satisfy `IsChartBaseChangeExchange` and `S₁`
  has the transported maps, the comparison through `t i` and `κ.hom.app i`
  is an isomorphism. This is `isIso_chartBaseChangeTransformMap` of
  `Langlands.Correspondence.Laumon.ChartBaseChangeStalks`.
- `chartRationalBaseChange_naturality`: if `S₀` and `S₁` have the transported
  maps, the comparison through `chartBaseChangeExchange` is natural in the
  index. This is `chartBaseChangeTransformMap_naturality` with
  `chartBaseChangeExchange_hom₃_naturality` and the naturality of `κ`.
- `chartRationalBaseChange_galois`: suppose `S₀` and `S₁` have the
  transported actions and `S₁` is equivariant. Then the comparison
  intertwines the arithmetic action at `x₀` (`rationalPointStalkAction`) with
  the action at `x₁` of the elements fixing `ι₁`. The proof is
  `pointStalkAction_comp_chartBaseChangeTransformMap` of
  `Langlands.Correspondence.Laumon.ChartBaseChangeEquivariance`. The motion of
  the points is `rationalStrictChartPoint_galois`, and the square of special
  fibres is `strictChartBaseChangeSpecial_galois`. The intertwining on
  vanishing cycles is `strictChartBaseChangeVanishing_act_comm` of
  `Langlands.Correspondence.Laumon.ChartVanishingBaseChangeAction`, with the
  equivariance of `S₁` for `κ.hom.app i`.
