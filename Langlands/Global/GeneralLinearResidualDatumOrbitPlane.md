# Stabilizer sums inside a plane integral

`HasOrbitIsometries` says that each permutation preserving the labels and
exponents is realized by a linear isometry of the Euclidean imaginary
parameter space at the specified real centre. `singleton_orbit_isometries`
proves this for the chart of singleton intervals with equal ranks whenever
the real centre is fixed. The permutations act on the centre space by
precomposition, preserving its defining equation because all weights are
equal. In Euclidean coordinates the squared norm is a sum of squares,
unchanged by reindexing.

If $(-\overline s)\circ\tau=s$, `pairedProbe_comp` proves the test is
invariant under this action. The first factor is invariant because $s$ is
fixed. In the reflected factor the permutation simply replaces $\tau$ by
another order returning to $s$, so `heightConcentration_reflected` applies.

Under `HasOrbitIsometries`, integrability of a kernel on the plane passes
to its stabilizer sum. `integral_probe` shows that for such a matching test
and an integrable product of kernel and test, replacing the kernel by its
stabilizer sum multiplies the integral by the order of the stabilizer. Each
isometry preserves volume, giving the identity by a change of variables
and finite summation. `HasScaledPlaneGrowth.orbit` transfers the growth
estimate to the sum on a family of such planes by the triangle inequality
and the coordinatewise supremum norm bound. These properties allow use of
the local vanishing order of the sum in the paired concentration estimate.
