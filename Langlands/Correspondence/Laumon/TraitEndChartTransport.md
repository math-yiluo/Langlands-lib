# Transport of vanishing-cycles stalks along an automorphism of the end trait

Let `g` be an endomorphism of a chart `f : X → Spec(endRing k)` over `Spec ν`,
with compatible extensions `νs`, `νK`, `νΩ`, `τ` of `ν`. Assume:

- `h : StrictTraitGenericPointsWeaklyEtaleStatement`: the generic points of
  the strict target trait are weakly étale (the Library proves it as
  `strictTraitGenericPointsWeaklyEtale`);
- the induced endomorphisms of the strict chart and of its geometric generic
  fibre are isomorphisms, and `τ` is bijective;
- the maps `Φ(u)` and the arithmetic actions of the maps `S` on the vanishing
  cycles are the transports from the functorial cones of specialization
  `chartSpecializationCone Λ f h` (hypotheses `hmap`, `hact`);
- `S` is functorial.

Then `isChartTraitTransport_of_cone` proves the property `IsChartTraitTransport`
of `Langlands.Correspondence.Laumon.LocalFourierBaseChange`. It holds for every
family of complexes `B i`, `B' i` with maps `κ i : Lg^* (B i) ≅ B' i`.

## Proof

Fix a member `i`.

1. The exchange of vanishing-cycles triangles is the one from
   `exists_isTraitEndExchange` (module
   `Langlands.Correspondence.Laumon.TraitEndExchangeTriangle`). It satisfies
   `IsTraitEndExchange`, and its third component is the transported cone
   component.
2. `isIso_traitEndStalkTransport` shows that the transport of stalks at a point
   `x : Spec(strictResidueRing k) → X_s` of the strict special fibre with
   `x ≫ s = Spec τ ≫ x` is an isomorphism, where `s = traitEndSpecial` is the
   endomorphism of the strict special fibre induced by `g`. Its map is the third
   component of the exchange, which is invertible by `IsTraitEndExchange`,
   followed by `Φ(Lπ^* κ)`, which is invertible by
   `isIso_map_of_isFunctorial`. `Spec τ` is an isomorphism
   because `τ` is bijective. Then `isIso_specialStalkTransport` (module
   `Langlands.Correspondence.Laumon.SpecialStalkTransportLaws`) applies.
3. `traitEndStalkTransport_intertwining` shows that the transport of stalks
   intertwines the stalk actions of `σ` and `σ'` at `x` under two conditions:
   `σ' ∘ νΩ = νΩ ∘ σ` as ring maps (`hσσ'`), and both `σ` and `σ'` act on `x`
   through their residue maps. The latter means
   `x ≫ s_σ = Spec (strictResidueGalois σ) ≫ x` (`hσ`) and likewise for `σ'`
   (`hσ'`), where `s_σ = strictChartSpecialGalois f σ` is the automorphism of
   the special fibre. These are the conditions of `IsChartTraitTransport` on
   `σ`, `σ'`. This is `pointStalkAction_intertwining` (module
   `Langlands.Correspondence.Laumon.SpecialStalkIntertwining`) with the following
   inputs:
   - the relation `traitEndThird_comp_map_intertwining` on vanishing cycles;
   - the Galois square of the special fibre;
   - the commutation of `Spec τ` with the residue automorphisms
     (`strictResidueGalois_comp_comm`).

The results are matched with the clauses of `IsChartTraitTransport` by
`exact_opaque`. The opaque constants are `leftDerivedUpperStarCompOfEq`,
`specialStalkTransport` and `pointStalkAction`. The Library definitions carry
abstracted proofs, and the kernel must not unfold these constants when it
compares the two forms.
