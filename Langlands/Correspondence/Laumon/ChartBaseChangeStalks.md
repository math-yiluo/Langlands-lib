# Stalks of the base change of vanishing cycles of two strict charts

The setting is that of `Langlands.Correspondence.Laumon.ChartVanishingBaseChange`.
`r : A₀ →+* A₁` is a ring map, `f : X ⟶ Spec A₀`, and
`ι₀ : A₀ →+* endStrictRing k`, `ι₁ : A₁ →+* endStrictRing k` satisfy
`ι₁ ∘ r = ι₀`. `Λ` is a commutative condensed coefficient ring. The weak
étaleness hypothesis `StrictTraitGenericPointsWeaklyEtaleStatement` is
assumed. `Langlands.Correspondence.Laumon.LocalFourierBaseChange` uses a base
change `t : ChartBaseChangeExchange` of the vanishing-cycles triangle of a
complex `B`, a family `S₁ : VanishingCyclesMaps` of maps of vanishing cycles
on the changed chart, and a map `e : B|_{X₁} ⟶ B₁` of inputs. From these it
builds the comparison of stalk complexes
`chartBaseChangeTransformMap` from `Φ(B)` at a geometric point `x₀` of the
strict special fibre to `Φ(B₁)` at a point `x₁` over `x₀`. This file proves
that this comparison is an isomorphism and is natural, when the maps of
vanishing cycles are the transported maps of the specialization cones.

A family `S` of maps of vanishing cycles on a strict chart is *transported*
when `S.map Λ g` is the map `FunctorialCone.transportMap` of
`chartSpecializationCone` for every `g`.

- `isIso_vanishingCyclesMaps_map`: a transported family sends the image
  `P.map g` of an isomorphism `g` under any functor `P` to an isomorphism.
  This is `FunctorialCone.isIso_transportMap_hom` of
  `Langlands.CategoryTheory.FunctorialConeTransportSquares`.
- `vanishingCyclesMaps_map_comp_eq`: a transported family carries the image
  under `P` of a commutative square to a commutative square, by
  `FunctorialCone.transportMap_map_comp_eq`.
- `isIso_chartBaseChangeTransformMap`: if the third component of `t` is
  invertible, `S₁` is transported and `e` is an isomorphism, the comparison
  `chartBaseChangeTransformMap` is an isomorphism. After unfolding it is the
  image under `pointComplexMap` and `L(x₁)^*` of a composite. That composite
  is a component of the natural isomorphism `leftDerivedUpperStarCompOfEq`,
  then the pullback of `t.hom₃`, then the transported map of the pullback of
  `e` to the strict chart (`strictChartProjection`). Each factor is
  invertible.
- `chartBaseChangeExchange_hom₃_naturality`: suppose the families `S₀` on the
  first chart and `S₁` on the changed chart are transported. Then, for
  `g : B ⟶ B'`, the third components of `chartBaseChangeExchange` for `B`
  and `B'` intertwine the maps of vanishing cycles of `g` and of its pullback
  to the changed chart. This is `strictChartBaseChangeVanishing_naturality`,
  rewritten with `chartBaseChangeExchange_hom₃`.
- `chartBaseChangeTransformMap_naturality`: take base changes `t`, `t'` of
  the triangles of `B` and `B'` and `g : B ⟶ B'`. Suppose their third
  components intertwine the maps of vanishing cycles of `g` and of its
  pullback, and `S₁` is transported. Then for maps `e`, `e'`, `g₁` of inputs
  on the changed chart with `L(b^*)(g) ≫ e' = e ≫ g₁`, the comparisons of
  stalk complexes intertwine the stalk maps of vanishing cycles of `g` at
  `x₀` and of `g₁` at `x₁`. The proof pastes the hypothesis on `t`, `t'` with
  the square of `vanishingCyclesMaps_map_comp_eq` for `he`
  (`comp_comp_eq_of_eq`). It then carries the result through
  `leftDerivedUpperStarCompOfEq`, `L(x₁)^*` and `pointComplexMap` by
  `map_map_comp_app_comp_map_eq`.

Several proofs apply lemmas with the tactic `apply_syntactic` of
`Langlands.Tactic.ApplySyntactic`. It takes implicit and instance arguments
from the goal instead of synthesizing them again, because the categories here
carry large instance terms.
