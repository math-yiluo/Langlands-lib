# Twists of the vanishing cycles of strict charts

Let `f : X ⟶ Spec (endRing k)` be a chart over the end trait of a field `k`,
`Λ` a commutative coefficient object, `W₀` a complex on `Spec k` whose
pullback `W = strictBaseLine f Λ W₀` to the strict chart is dualizable (`hW`),
and `B` a complex on `X`. Let `S` be the maps of vanishing cycles of the
strict-chart cone system `chartConeSystem f h coeff`.

* `isVanishingBaseLineTwist_chart`: the map
  `vanishingBaseLineTwist f Λ h W₀ B : Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` satisfies
  `IsVanishingBaseLineTwist` for `S` (module
  `Langlands.Correspondence.Laumon.LocalFourierBaseChange`), which has three
  clauses:
  - the map is an isomorphism;
  - it is the third component of a morphism from the vanishing-cycles triangle
    of `B ⊗ W₀|_X` to the triangle `vanishingBaseLineTensorTriangle`, whose
    first two components are `specialBaseLineTensorIso` and
    `nearbyBaseLineTwist`;
  - it is compatible with the Galois actions on both sides.

SGA 7 XIII (2.1.2.4), printed p. 100, gives the specialization triangle
whose third vertex is the vanishing-cycles term. The compatibility proved here
is an internal consequence of the cone construction, on a fixed chart over `k`
with a fixed coefficient ring. It is the twist clause of
`IsVanishingBaseLineSystem`, which is part of the vanishing-cycles input
`VanishingBaseLineSystemStatement` of the reductions in module
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`.

## Proof

The first two clauses are `isIso_vanishingBaseLineTwist_and_exists` (module
`Langlands.Correspondence.Laumon.VanishingBaseLineTwist`). The Galois clause
is `vanishingBaseLineTwist_galois` (module
`Langlands.Correspondence.Laumon.VanishingBaseLineGalois`), applied at each
Galois element `σ` with `strictRingGalois_comp_endStrictRingHom σ`.
