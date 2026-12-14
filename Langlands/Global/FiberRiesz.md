# Fiber measures from continuous densities of weighted integrals

For a continuous map $q:X\to Y$, `IsRealTestDensity` expresses that the image of $f\,d\mu$ has density $D$ against $\rho$, tested by continuous real weights. Both $f$ and $D$ are continuous with compact support.

Suppose both spaces are locally compact Hausdorff, $X$ is second countable, both measures are finite on compact sets, and $\rho$ is positive on nonempty open sets. If every real test has such a density, `exists_continuous_fiber_density` constructs a family of measures finite on compact sets satisfying `HasContinuousFiberDensity`.

The square of the difference proves uniqueness of continuous densities, and testing against the nonpositive part proves positivity. Evaluation at each level is therefore a positive linear functional. The Riesz representation theorem gives a measure for every level. At a support point lying over a different level, one could use a nonnegative test multiplied by a continuous level cutoff to obtain a strictly positive integral that must vanish. This proves concentration on the fiber. Taking real and imaginary parts of the weights and then of the tests gives the complex integral identity and continuity.
