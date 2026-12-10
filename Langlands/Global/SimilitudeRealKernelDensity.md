# Real exponential volume ratios at the special unitary kernel

The exponential chart at the identity maps sufficiently small open
coordinate boxes to open subsets of the group. Each such image lies in
the compact image of the corresponding closed coordinate box.

The real similitude slice has the trace-density limit from
`HasSliceTraceDensity`. On the special unitary group, the chart in
`SimilitudeRealSpecialUnitaryChart` and the nondegenerate trace form in
`SimilitudeRealSplitTraceForm` give a Haar measure of density one by
`exists_normalizedExponentialHaar`. The measure is selected as
`realSpecialUnitaryTraceHaar`.

Use the concatenation of a central basis and a special unitary basis for
the slice. At scale one, its normalized mass tends to the product of the
square roots of the absolute trace Gram determinants of these two bases.
The normalized special unitary box mass tends to its own Gram factor,
which is positive. Division of the limits leaves the central factor.
The powers of the side width cancel except for the central coordinate
volume.
