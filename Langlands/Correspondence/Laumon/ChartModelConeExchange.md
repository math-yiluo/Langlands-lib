# The exchange of cone triangles along an endomorphism of a chart model

This file works on a strict chart over a trait, with its nearby-cycles model
`traitNearbyModel ι f`. Take endomorphisms `t` of the total space (the strict
chart), `s` of the special fibre and `e` of the geometric generic fibre that
commute with the inclusions `i` and `j`. `chartModelHom` packages them as an
endomorphism of the model.

The functorial cone triangles `chartConeTriangle` of specialization exchange
along this endomorphism like the arithmetic automorphisms in
`Langlands.Correspondence.Laumon.ChartConeActionTrait`. The hypotheses are as
follows: the exchange and its triangle versions need `t` to be an isomorphism
(`[IsIso t]`); the formula for the second component and the invertibility
results also need `e` to be an isomorphism (`[IsIso e]`); and the cone triangles
of the chosen cone `chartSpecializationCone` and the second-component formula
use the weak étaleness of the generic points of strict traits, an explicit
hypothesis `h : StrictTraitGenericPointsWeaklyEtaleStatement`.

- `chartModelExchange` (under `[IsIso t]`) is `genExchange` applied to the
  squares `hi` and `hj`. It is a natural map from the pullback along `s` of the
  cone triangle of `K` to the cone triangle of `Lt^* K`.
- `chartModelExchange_hom₁` (under `[IsIso t]`): its first component is the
  pullback comparison of the special fibres. `chartModelExchange_hom₂` (under
  `h`, `[IsIso t]` and `[IsIso e]`): its second component is the pullback
  exchange of nearby cycles `(chartModelHom …).pullbackExchange`. This is
  because the pullback exchange is the derived exchange
  `derivedUnitExchangeSnd` of the pullback comparisons of the squares
  (`chartModelPullbackExchange_eq`).
- `chartModelConeTriangleHom` (under `h` and `[IsIso t]`) composes the exchange
  at `P` with the cone triangle of an isomorphism `c : Lt^* P ≅ P'`. This is
  `FunctorialCone.exchangeTriangle₂` of
  `Langlands.CategoryTheory.FunctorialConeExchangeChange`. Its three components
  are computed by `chartModelConeTriangleHom_hom₁` and `_hom₃` (under
  `[IsIso t]`) and `_hom₂` (under `[IsIso t]` and `[IsIso e]`).
- `isIso_chartModelPullbackExchange`: when `t` and `e` are isomorphisms, the
  square of `j` is cartesian. So the pullback exchange of nearby cycles is an
  isomorphism by `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isOpenImmersion`.
- `exists_chartModelVanishingTriangleHom` (under `h`, `[IsIso t]` and
  `[IsIso e]`) transports `chartModelConeTriangleHom`
  to the chosen vanishing-cycles triangles `chartVanishingTriangle`. It uses
  `exists_mapTriangle_hom_transportHom` of the cone `chartSpecializationCone`.
  This gives a morphism from the pullback along `s` of the vanishing-cycles
  triangle of `P` to that of `P'` with the following components:
  - first, the pullback comparison of the special fibres
    (`pullbackSquareComparison` for the square `commSq_i`) followed by the
    derived special-fibre pullback `(L i^*).map c.hom`;
  - second, the pullback exchange of nearby cycles followed by the
    nearby-cycles map `Ψ.map c.hom`;
  - third, the transport of the third component of `chartModelConeTriangleHom`.

  The first two components are isomorphisms, and both triangles are
  distinguished. So the third component is an isomorphism
  (`isIso₃_of_isIso₁₂`).

All statements are generic in the trait map `ι` and the endomorphisms. The
endomorphisms induced by an automorphism of the end trait, such as the
reflection `t ↦ −t` (Laumon (1987), printed p. 163), are one instance
(`Langlands.Correspondence.Laumon.TraitEndExchangeTriangle`).
