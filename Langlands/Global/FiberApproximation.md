# Approximation of real tests with continuous densities

This is a consequence of the positivity result in `FiberRiesz`. Let $q:X\to Y$
be continuous between spaces with their Borel measures, finite on compact sets.
Suppose $Y$ is Hausdorff and its measure is positive on nonempty open sets.
All tests and densities below are continuous, real and compactly supported.

`HasRealTestDensity` expresses existence of such a density. Scalar multiplication and finite sums preserve this property by linearity of the integral identity.

`HasRealTestDensity.of_approximation` assumes a nonnegative test $w$ with
density $W$. If for every $\epsilon>0$ the test $f$ admits an approximant $g$
with a density and $|g-f|\le\epsilon w$, then $f$ has a density as well.
The density identity pairs each test with every continuous weight pulled back
from $Y$.

Positivity applied to differences proves monotonicity. Applying it in both
directions gives `IsRealTestDensity.dist_le`, which transfers a bound by
$a w$ on absolute differences to a bound by $aW$ on the density differences.
Use approximants with errors $w/(n+1)$. Their densities are uniformly Cauchy
since $W$ is bounded, so the pointwise limit is continuous. Passing to the
limit in the difference bound yields errors at most $W/(n+1)$ and puts the
support of the limit inside the union of the supports of $W$ and the first
density. On each side of the integral identity the absolute value of the
limit plus the corresponding majorant, multiplied by the absolute value of
the weight, gives an integrable bound. Dominated convergence proves the claim.
