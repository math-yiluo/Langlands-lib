# The Galois action on nearby cycles and on their stalks

`Langlands.Henniart.Laumon.nearbyStalkGalois` proves `NearbyStalkGaloisStatement`
([statement](NearbyCycles.md)). The proof assembles laws proved in the following modules:

- [`NearbyCyclesGaloisAction`](NearbyCyclesGaloisAction.md): the exchange maps on the nearby
  cycles of the chart;
- [`NearbyCyclesGaloisStalk`](NearbyCyclesGaloisStalk.md): the moving maps, transports and
  coefficient actions on the stalks;
- [`NearbyCyclesRationalGaloisProof`](NearbyCyclesRationalGaloisProof.md): the action at the
  lift of a rational point.

## The clauses

- The first conjunct, `RationalNearbyStalkGaloisStatement`, is `rationalNearbyStalkGalois`.
- Invertibility of `nearbyCyclesAction` is `isIso_nearbyCyclesAction`.
- The unit law takes `e := strictChartSpecialGalois_one h1` and `nearbyCyclesAction_one`.
- The composition law takes `e := strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ'` and
  `nearbyCyclesAction_mul`.
- The inertia agreement takes `e := strictChartSpecialGalois_of_mem_fixingSubgroup σ hI hσ`
  and `nearbyCyclesAction_of_mem_fixingSubgroup`.
- Naturality is `nearbyCyclesAction_naturality`.
- At a point `x`, invertibility of the moving map is `isIso_arithmeticNearbyStalkMove`.
- The composition laws at `x` take `e := specMap_ofHom_comp_ofHom τ τ'`, with
  `arithmeticNearbyStalkTransport_mul` for the transport and
  `arithmeticNearbyStalkAction_mul` for the coefficient action.
- The unit law of the coefficient action is `arithmeticNearbyStalkAction_one`.

## The composition isomorphisms in the goal

Two clauses contain the composition isomorphism `leftDerivedUpperStarCompOfEq Λ e` for the
proof `e` produced above: the composition law of `nearbyCyclesAction` and that of the
transports. For these clauses the module proves `nearbyCyclesAction_mul_of_eq` and
`arithmeticNearbyStalkTransport_mul_of_eq`. They state `nearbyCyclesAction_mul` and
`arithmeticNearbyStalkTransport_mul` for an arbitrary isomorphism `c` with
`leftDerivedUpperStarCompOfEq Λ e = c`, and are proved from them by `subst`.

In the main proof, `generalize` replaces the composition isomorphism in the goal by a variable
`c`, with all its arguments read off from the goal. After `revert c`, the goal is closed by the
lemma. The goal and the lemma are therefore compared with `c` a variable, and the composition
isomorphism is never unfolded.
