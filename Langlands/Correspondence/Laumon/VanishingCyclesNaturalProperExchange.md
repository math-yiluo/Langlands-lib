# Natural proper exchange of vanishing cycles on strict charts

`VanishingCyclesNaturalProperExchangeStatement` states a coherence premise for the
chosen specialization cones of `VanishingCycles`. It applies to a morphism
`π : X₁ ⟶ X₂` over `Spec A` for which the induced map `c` on the strict charts for
`ι : A →+* endStrictRing k` is proper. Write `c_s` for the map on special fibres.
The premise gives systems `S₁` and `S₂` on the two charts, each satisfying
`VanishingCyclesMaps.IsSystem`. For each condensed commutative coefficient ring
it gives a family of maps `t_K : Φ₂(Rc_* K) ⟶ Rc_{s*} Φ₁(K)` on the derived category
of the first strict chart. The type of `t_K` is `VanishingCyclesExchangeThird`.

`IsNaturalVanishingCyclesProperExchange` records three laws.

1. Each `t_K` belongs to a morphism of specialization triangles whose first
   component is special-fibre base change and whose second is the nearby-cycles
   exchange of `traitNearbyModelMap`.
2. The family `t` is natural in morphisms of strict-chart complexes for the
   vanishing-cycles functoriality of `S₁` and `S₂`.
3. For an arithmetic complex `B` on `X₁`, `vanishingCyclesArithmeticExchange`
   first applies `Φ₂` to the base change map for `strictChartProjectionSquare`,
   then applies `t` at the strict pullback of `B`. This composite intertwines
   `S₂.act` on `Rπ_* B` with the action on `Rc_{s*} Φ₁(B)` obtained from `S₁.act`
   on `B`. The latter action uses the base change map of
   `strictChartSpecialGaloisSquare`. That square commutes by the universal
   property of the special-fibre and strict-chart pullbacks.

The premise comes from the specialization triangle of Deligne, SGA 7 II,
Exposé XIII (1.4.2.2), printed pp. 97–98, and the proper exchange (2.1.7.1),
printed p. 101. In the classical setting the exchange arises from morphisms of
functors in the geometric special and generic fibres, carrying the Galois action.
The Lean premise asks for coherence of the cone maps for the Library's choices
of cones and systems, in the category of pro-étale complexes. It concerns the
maps themselves. Invertibility with finite or adic coefficients is a separate
base change property, expressed in `VanishingCycles` for its corresponding
coefficient hypotheses.
