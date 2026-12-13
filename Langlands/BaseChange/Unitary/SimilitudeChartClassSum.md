# The finite orbital sum for spherical extensions

`ChartOrbitalDisintegration.IsFibration.classSum` derives the analytic
comparison `ChartOrbitalClassSum` from a normalized Weil fibration,
`ChartClassIndexing`, and the hypotheses on level, scalar separation,
support and ambient integrability. This is the finite sum relevant to the
similitude products in Kottwitz (1986), §4, pp. 249–250 and Clozel (1990),
§6.1, pp. 282–285.

`chartFibreOrbit` evaluates the ambient extension on the orbit at a lift
$g$ followed by a chart element $j$. When the twisted conjugate at $g$
belongs to the chart, the multiplier of $g$ is eligible by class indexing.
The multiplier of $j$ belongs to the denominator in that indexing, so $gj$
is eligible too. The spherical extension thus agrees with the chart test
on the entire fibre. Right translation of the ambient orbit by a level
element $k$ changes the argument of the test by left multiplication by
$k^{-1}$ and right multiplication by the twist of $k$. Stability of the
level and bi-invariance give invariance of the orbit function.

For any representing family the scalar pieces are compact and measurable.
Their masses are one by the two normalizations of the scalar measures.
The separation and support hypotheses yield disjointness and coverage via
`SimilitudeChartClassPieces`. The orbit function is continuous by descent.
`WeilFibreSum` gives absolute convergence at each chosen lift and computes
the ambient integral as a sum over those lifts. Replacing the extension
by the chart test there gives the asserted formula.
