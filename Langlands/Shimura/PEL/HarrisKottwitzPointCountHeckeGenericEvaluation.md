# Point-count Hecke coefficient evaluation in a fine-level chart

The common fine-level model carries a lift of each Hecke leg to the
single-place coefficient cover. Composing an étale chart with the map to
the Hecke intersection gives an étale chart on the intersection. The lift
over the intersection is constructed by the pullback universal property.

The `transport_evaluation` field of `PointCountHeckeCoefficients` gives the
scaled lattice map for successive inverse images on the fine-level chart.
`inverseImageAssociatedSectionEvaluation_comp_etale` identifies each
successive evaluation with evaluation in the corresponding projected frame.
Naturality of the restriction and constant sheaf comparisons gives
`cmHarrisPointCountHeckeFrameChart_transport` on the chart over the
intersection.

On `cmHarrisPointCountHeckeRefinementChart`, the first pullback projection
recovers the fine-level lift. The lift comparison
`cmHarrisPointCountHeckeGenericChart_lift_projection` then identifies its
projection to the coefficient cover on the conjugate trait with that of the
normal leg having the same translating element.
