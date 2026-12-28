# Transport of ordinary stabilizer measures

`OrdinaryMeasuresCorrespond` in `LieTrace.OrdinaryUnit` expresses matching
through the exponential comparison of a pair of additive Cartan measures.
`OrdinaryMeasuresCorrespond.map_haar` proves that a witnessing ordinary
diagram gives an isomorphism of the rational stabilizers carrying the
endoscopic Haar measure to the ambient one. The field is a nonarchimedean
local field of characteristic zero. There is no restriction on ellipticity.

## From a diagram to the exponential comparison

For a regular chart `X`, `RegularChart.points` uses `stabilizerStatement` to
identify its torus points with the actual stabilizer. Conjugating the map on
torus points by these identifications gives `RegularChart.torusMap`.
`RegularChart.continuous_cartan` proves continuity of the linear Cartan
isomorphism by extending a linear map into the ambient vector space and
using the module topology.

Suppose the torus isomorphism induces the Cartan identification in the
sense of `RegularChart.Induces`. Pull a small exponential chart for the
source torus back to the source Cartan. On this neighborhood the source
exponential is obtained by applying the inclusion to the torus exponential,
by uniqueness. Naturality for the torus isomorphism and for the target
inclusion then gives `Induces.exp`.

Intersect this neighborhood with the one witnessing `CartanExponential`.
For a vector there, existence of its source exponential, uniqueness of the
target exponential and injectivity on stabilizers give the reverse graph
implication as well. Thus the exponential image of each sufficiently small
open neighborhood of zero corresponds under the two homeomorphisms.
Taking preimages in the two pushforward measures proves
`Induces.cartanExponential_map`. Uniqueness in `cartanExponentialExists`
for the target additive Haar measure identifies the pushed group Haar
measure with the specified target measure. This yields `Induces.map_haar`
and its ordinary diagram specialization.

## Common compact mass

`HasCompactMass` records the mass of a compact subgroup containing every
compact subgroup. This is the subgroup in the mass-one convention of
`Weighted.LieSumData.Measures.Standard`. Its mass is unique and transports
by a topological group isomorphism. In the locally compact second countable
Hausdorff setting, evaluating the Haar proportionality identity on this
subgroup shows that its mass gives the scalar relative to a measure with
compact mass one.

The common norm kernel of the rational chart torus is compact by
`Plancherel.torusNormKernelCompactness`, open by
`Plancherel.isOpen_rationalCommonNormKernel` and contains every compact
subgroup by `Plancherel.compactSubgroup_le_rationalCommonNormKernel`.
Transport to the stabilizer proves `RegularChart.exists_compactMass`.
Consequently `OrdinaryMeasuresCorrespond.compactMass` gives a single
strictly positive finite mass for both stabilizers of a matching pair.
