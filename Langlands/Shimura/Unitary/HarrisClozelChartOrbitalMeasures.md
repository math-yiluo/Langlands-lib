# Orbital measures for a prescribed chart volume

`orbitalMeasuresOfHaar` constructs a system of orbital measures on a subset
of a second countable locally compact Hausdorff group with a continuous
twist. It takes right invariant Haar measures on the group and on the
twisted centralizers. The centralizers are closed by continuity of the
twist, so `compatibleMeasureExists` supplies the quotient measures.
`orbitalMeasures_quotient_eq` uses `IsCompatible.unique` to identify a
quotient measure with any other compatible one for the same ambient and
centralizer measures.

`exists_chartOrbitalMeasures` applies this construction in an unramified
unitary chart at a regular semisimple point. Assume local compactness and
second countability of both groups, continuity of the chart twist, and
right invariant ambient Haar measures. For a prescribed tangent volume,
`exists_transportedHaar_of_regular` supplies associated Haar measures on
the ordinary centralizers throughout the stable class and on the twisted
centralizers throughout its norm preimage. Choose these pointwise and
extend both families by the construction above. All points use the same
reference volume even though the conjugators are chosen separately.
