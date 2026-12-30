# The normalized axis of an oriented root ray

This is an internal geometric step for the split archimedean reduction of AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. It explains why charts for the same oriented direction impose a common split parameter.

`RayAxis S α H` places `H` on the line trace-dual to `α` and requires the multiplicity-weighted sum of all roots on that ray to take value two on `H`. The value excludes the zero dual form, so `raySum_unique` gives uniqueness. A gallery crossing the ray contains an adjacent step crossing it. Taking the difference of the two half sums in the reverse order shows that the opposite ray sum is the negative. Thus negating the axis gives the normalized axis for the opposite ray.

For `PhaseChart.rayAxis`, transport the rank-one trace identity by invariance of the trace pairing. The difference of the two half sums is the ray sum, which is proportional to the direction. The rank-one identity for the value of this difference supplies the normalization. This argument applies separately to any crossing with a real or complex split chart and does not use a common choice of charts.
