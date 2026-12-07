# Twists of vanishing cycles by complexes from the base: the system on every chart

Module `Langlands.Correspondence.Laumon.VanishingBaseLineSystemProof`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.VanishingBaseLineCoefficient`,
`Langlands.Correspondence.Laumon.VanishingBaseLineTwistClause`,
`Langlands.Correspondence.Laumon.VanishingBaseLineTrivialization`,
`Langlands.Correspondence.Laumon.ChartConeCoefficientLaws`,
`Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleProof` and
`Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas`.

## Statement

* `vanishingBaseLineSystem : VanishingBaseLineSystemStatement` (statement in
  the module `VanishingBaseLineReductionStatement`). On every chart
  `f : X ⟶ Spec (endRing k)` over the end trait of a finite field `k` there are
  a system `S` of maps on the chosen vanishing cycles that is functorial,
  equivariant and compatible with the coefficient changes
  (`VanishingCyclesMaps.IsFunctorial`, `IsEquivariant`,
  `IsCoefficientCompatible`) and a family `θ` of comparisons
  `Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` that is a system of twists of vanishing cycles
  for `S` (`IsVanishingBaseLineSystem`): for every dualizable `W₀` on `Spec k`
  its pullback `W` to the strict chart is dualizable and every `θ Λ W₀ B` is a
  twist of vanishing cycles (`IsVanishingBaseLineTwist`) compatible with the
  trivializations of `W` (`IsVanishingBaseLineTrivialization`), and the family
  commutes with every coefficient change `T_a`
  (`IsVanishingBaseLineTwistCoefficient`).

This is the part of the twists of vanishing cycles by lines from the base
that SGA 7 II, Exposé XIII (2.1.1)–(2.1.2), printed pp. 98–100, and Laumon
(1987), (2.5.2), printed p. 165, use before the unramified lines enter.

## Proof

Let `h = strictTraitGenericPointsWeaklyEtale` (module
`StrictTraitGenericWeaklyEtaleProof`): the generic part of every strict chart
is weakly étale. The system is
`S = (chartConeSystem f h (fun a _ K => chartConeCoefficient f h a K)).toMaps`,
the maps transported from the cones of specialization of the strict chart with
their arithmetic action and the coefficient comparisons `chartConeCoefficient`.
It is functorial by `VanishingCyclesConeSystem.toMaps_isFunctorial`,
equivariant by `toMaps_isEquivariant` applied to `chartConeSystem_isEquivariant`,
and compatible with the coefficient changes by `toMaps_isCoefficientCompatible`
applied to `chartConeSystem_isCoefficientCompatible` (modules
`VanishingCyclesMapsReduction`, `ChartConeActionLaws` and
`ChartConeCoefficientLaws`).

The family is `θ Λ W₀ B = vanishingBaseLineTwist f Λ h W₀ B` (module
`VanishingBaseLineTwist`), defined for every `W₀`. For dualizable `W₀`, the
pullback `W` is dualizable by `isDualizable_strictBaseLine` (module
`NearbyBaseLineTwistLemmas`); then `θ Λ W₀ B` is a twist of vanishing cycles by
`isVanishingBaseLineTwist_chart` (module `VanishingBaseLineTwistClause`) and is
compatible with the trivializations of `W` by
`isVanishingBaseLineTrivialization_chart` (module
`VanishingBaseLineTrivialization`). For a coefficient change `a : Λ ⟶ Λ'` and
dualizable `W₀`, the pullback of `T_a W₀` is dualizable by
`isDualizable_baseLineCoefficientChange` and `isDualizable_strictBaseLine`, and
the coefficient clause is `isVanishingBaseLineTwistCoefficient_chart` (module
`VanishingBaseLineCoefficient`).
