# The base change of vanishing cycles of two strict charts intertwines the Galois actions

The setting is that of `Langlands.Correspondence.Laumon.ChartVanishingBaseChange`:
`r : A₀ →+* A₁`, `f : X ⟶ Spec A₀`, `ι₀`, `ι₁` with `ι₁ ∘ r = ι₀`, a
commutative condensed coefficient ring `Λ` and the weak étaleness hypothesis
`StrictTraitGenericPointsWeaklyEtaleStatement`. An element `σ` of
`Gal(endGenericClosure k/endField k)` fixing `ι₀` and `ι₁` acts on the cone
triangles of specialization of both strict charts (`chartAct`,
`chartActTriangle`). It also acts on the vanishing cycles. `b` denotes the map
of strict special fibres `strictChartBaseChangeSpecial`, and `s₀`, `s₁` the
actions of `σ` on the two strict special fibres. This file shows that the base
change of the strict charts intertwines these actions.

Two abstract lemmas restate pasting relations after rewriting along
equations: `comp_map_comp_comp_eq_of_comm_of_eq`, a form of
`comp_comp_comp_eq_of_comm` of
`Langlands.CategoryTheory.FunctorialConeTransportSquares`, and
`comp_map_comp_eq_comp_map_comp_of_eq`.

- `chartAct_eq_exchangeAct₂`: the action of `σ` on the third vertices of
  the cone triangles of a strict chart is `FunctorialCone.exchangeAct₂` of
  the change of chart `chartChangeExchange` from the chart to itself along
  the Galois squares `traitNearbyModelGalois`. This holds by `rfl`.
- `strictChartBaseChangeExchangeAct₂_eq`: the map of third vertices of the
  base change of the strict charts is `exchangeAct₂` of the change of chart
  along the squares of `strictChartBaseChangeModelHom`, at the pullback of
  `B`, with the pullback comparison of the input square as input map. This
  also holds by `rfl`.
- `strictChartBaseChangeConeTriangle_hom₃_comm_aux` states the commutation
  with the actions and the base change written as such maps of third
  vertices. It is `exchangeAct₂_chartChangeExchange_comm_of_coherence` of
  `Langlands.Correspondence.Laumon.ChartConeChangeCommute`. The squares come
  from `strictChartBaseChangeModelHom` and `traitNearbyModelGalois`. The
  relations between them are `strictChartBaseChangeIso_galois`,
  `strictChartBaseChangeSpecial_galois` and
  `strictChartBaseChangeGeneric_galois` of
  `Langlands.Correspondence.Laumon.StrictTraitBaseChangeGalois`. The
  coherence of the inputs is
  `leftDerivedUpperStarCompOfEq_pullbackSquareComparison_coherence`.
- `strictChartBaseChangeConeTriangle_hom₃_comm`: on the third vertices of the
  cone triangles, `L(b)^*` of the action on the first strict chart followed
  by the base change equals `L(s₁)^*` of the base change followed by the
  action on the changed strict chart. This holds up to the identifications
  of `L(s₁ ≫ b)^* = L(b ≫ s₀)^*`. The proof identifies the three maps with
  maps of third vertices (`chartActTriangle_hom₃`,
  `strictChartBaseChangeConeTriangle_hom₃` and the two lemmas above) and
  applies the auxiliary statement.
- `strictChartBaseChangeVanishing_comm` is the same relation on the vanishing
  cycles for the comparison `strictChartBaseChangeVanishing` and the actions
  transported from the cone triangles. It follows by
  `FunctorialCone.app_comp_map_transportHom_comp_transportHom`.
- `strictChartBaseChangeVanishing_act_comm` restates it for families `S₀`,
  `S₁` of maps of vanishing cycles. Their actions at `B` and at its pullback
  must be the transported ones, and the comparison is followed by the map
  `S₁(e)` of a morphism `e : B' ⟶ B₁` that intertwines the actions of `S₁`.
  The proof is `comp_map_comp_comp_eq_of_comm_of_eq`.

Several proofs use the tactics `apply_syntactic` and `apply_syntactic_congr`
of `Langlands.Tactic.ApplySyntactic`. They take implicit and instance
arguments from the goal, because the derived categories here carry large
instance terms.
