# Pulling a stable fibre match back from a linear chart

`MatchesOnFibre` quantifies `IsStableFibreMatching` over the structural
hypotheses and all choices of base point, representatives and conjugators
for fixed ambient measures and functions. Its implication form requires
the caller to supply the structural hypotheses.

`MatchesOnFibre.pullback` uses an isomorphism of topological groups
$e:G\to L$ intertwining the twists, sending the chosen point to the chart
point and carrying the inclusion of the ordinary group to its chart
inclusion. Assume the original linear group is locally compact, second
countable and Hausdorff with continuous twist, multiplication on the
ordinary group is measurable, and the two ambient measures are Haar.
Matching in the chart with the image linear measure gives matching with
the original measures for the linear test pulled back along $e$ and the
unchanged ordinary test.

The proof transports the structural hypotheses through $e$, including
commutativity of the commutant and the fixed point description of the
inclusion. It maps the given representatives to the chart using the
constructions of `HarrisClozelStableMatchingTransport`, then applies
`IsStableFibreMatching.of_equiv` to the inverse chart and the identity on
the ordinary group. Composition of the two measure maps is the identity.
