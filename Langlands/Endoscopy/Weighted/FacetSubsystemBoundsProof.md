# Ambient bounds for a full-rank root subsystem

`subsystemBounds` proves `SubsystemBoundsStatement` of
`FacetSubsystemMotion`. Under the Waldspurger prime and rank assumptions,
let the ambient chart be normalized by words, realize a transport, and
restrict to the subgroup chart. Suppose \(v,w\) solve the ambient position
equations. If a rational point \(m\) carries \(v\) to \(w\) in the subgroup,
including the required character heights, its ambient image carries the
geometric Lie bounds at \(v\) to those at \(w\) at every rational depth.

The proof first establishes `facetCrossExtension`, which allows the
target charts to be conjugated by a geometric subgroup point as in
`FacetCrossExtensionStatement`. The argument works directly with the
split Lie filtrations. `SubsystemMotion.transported_displacement` first
identifies the transported ambient bounds with those at \(w+c\). The
direction \(c\) is invariant under the target transport and annihilates
the subsystem roots. `SubsystemMotion.displacement_zero` uses the
character heights to show that \(c\) annihilates every ambient root.
`SubsystemMotion.splitBound_add_iff` then removes \(c\) from the bounds.

The ambient height equality follows by applying the subgroup height
equality to the restriction of each ambient character, using
`Chart.Restricts.character` and `Chart.valuationHeight_map`.
Finally `LeadingMotion.extend` specializes to the identity change of
chart, and its bounds component gives the required proposition.
