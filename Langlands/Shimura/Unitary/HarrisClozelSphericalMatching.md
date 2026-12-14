# Spherical matching on the rational division group

`sphericalDivisionFunction` evaluates a rational spherical Hecke test with complex values after the local division group is identified with the product of general linear groups by the unramified chart.

`isMatchingAt_of_unitaryStableMatching` derives `IsMatchingAt` for this pullback and the complex unitary test from `UnitaryStableMatching`. The two ambient Haar measures are assumed right invariant and normalized to give volume one to their respective chart levels. Pushing forward the division measure preserves this normalization since the division level is exactly the preimage of the linear level. Intertwining identifies the chart twist with a continuous conjugate of the local twist.

For each regular rational unitary element, the chart sends its local image to the inclusion of its diagonal unitary point. Apply `isChartOrbitalMatch_diagonal` and `isStableFibreMatching_of_chart` there, then use `MatchesOnFibre.pullback` to return to the original group. This works with all the representatives and conjugators quantified in `IsMatchingAt`.

`isMatchingAt_spherical` applies this derived comparison to the image of the linear test under a given spherical base change at an unramified prime. It uses `UnitarySphericalFundamentalLemma` as a hypothesis.
