# Normalized tensor tests on a packet chart

This is a change of coordinates in the regular germ calculation of
AGIKMS, Appendix D.3, pp. 183–185. `CalibratedTensorTests` asks for a
function on source regular indices and Weil data for the two given
pairings. The Weil data satisfy `Kottwitz`, the function has value
`normalizedNilpotentFactor forms.Δw forms.Δopp 1` at the distinguished
index, and `TensorTests` holds with this very function and the specified
measures and matching relation.

`CalibratedChartStatement` fixes the sign splitting of a `TablePlace`,
a family containing its three keys and a tensor packet on its two
factors. Take the charts, groups, character germs, tensor expansion,
actions, invariant fibres, orbit and symmetry hypotheses of
`TableOrderedInputs`. Suppose the source chart intertwines the actions
on the Lie space. The exponential on the connected table group must have
the same domain as the source germ chart and be its transport there.
Assume `CalibratedTensorTests` on the table group with its Haar measure,
the two connected factor charts, the source Lie measure, and the
product of the factor Lie measures. Matching here is `chartMatches`.

Then `TableOrderedInputs` holds for the given split. In particular, one
choice of normalized data works for all triples of realizing
coordinates. This applies to an individual table place and makes no
assumption that every sign splitting arises at such a place.
