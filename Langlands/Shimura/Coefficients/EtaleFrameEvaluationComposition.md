# Evaluation in a frame along successive inverse images

The composition law for inverse-image evaluation specializes to the identity
map of the pulled-back cover. This gives
`inverseImageAssociatedSectionEvaluation_comp_pullback`, comparing the
evaluation in an iterated pullback lift with that in the lift for the
composite map.

If the last map is étale, `inverseImageAssociatedSectionEvaluation_comp_etale`
uses the same chart as an étale object over the intermediate scheme.
`etaleCompositeFrameProjection` gives its lift to the intermediate cover.
The map to the original covering scheme determines this lift, because the
other projection is fixed by the chart. The proof uses the étale restriction
comparison and its naturality in the associated sheaf comparison.
