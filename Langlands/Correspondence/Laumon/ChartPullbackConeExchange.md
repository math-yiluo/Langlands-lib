# Pullback of specialization cone triangles

`chartPullbackConeExchange` compares the pullback of the target chart's specialization cone
triangle with the source chart's specialization cone triangle evaluated at the pullback.
It is induced by the square of specialization on modules. The square uses the pullback
comparison on the special fibres and the mate of the pullback comparison on the generic
fibres. `derivedConeTriangleExchangeWithUnit` passes the mapping cone comparison to the
derived categories using the computation unit for the cone on the source chart.

`chartPullbackConeExchange_hom₁` identifies the first vertex, in the coordinates of the
special-fibre restrictions, with the derived pullback comparison. The proof uses the
compatibility of the derived pullback comparison with its calculation on complexes.

`chartPullbackConeExchange_hom₂` identifies the second vertex with
`derivedUnitExchangeSnd`. The proof pastes the cochain computation of the
generic exchange mate with those of the generic and special pullback
comparisons, then applies `unitConeExchangeWithUnit_hom₂`.

`chartPullbackConeExchange_eq_genExchange` identifies the cone exchange for a chart
automorphism with `genExchange`. Pullback along the automorphism preserves K-injective
complexes, on which the cone computation unit is invertible.
