# Fiber measures from compact open tests

`openFiberTest` bundles the indicator of a compact open subset as a real
continuous function with compact support. The Hausdorff hypothesis makes the
subset closed, so its indicator is continuous.

Let $q:X\to Y$ be continuous between locally compact Hausdorff spaces with
Borel measures finite on compact sets. Suppose $X$ is totally disconnected
and every nonempty open subset of $Y$ has positive measure.
`hasRealTestDensity_of_compact_open` deduces existence of a continuous
compactly supported density of every real test from the corresponding
property of indicators of compact opens.

Indeed, a finite cover by compact open neighborhoods puts the support of a
test inside a compact open $K$. Restrict to $K$ and apply the finite
approximation theorem for continuous functions on a profinite space to the
neighborhood of the diagonal defined by distance less than $\epsilon$.
The resulting finite sum of multiples of clopen indicators extends by zero
and has a density by linearity. The error is bounded on all of $X$ by
$\epsilon$ times the indicator of $K$. This is precisely the hypothesis of
`HasRealTestDensity.of_approximation` in `FiberApproximation`.

When $X$ is also second countable, `exists_fiber_density_of_compact_open`
combines this result with `exists_continuous_fiber_density` in `FiberRiesz`.
It gives measures finite on compact sets and concentrated on the respective
fibers, with the continuity and complex integral identities of
`HasContinuousFiberDensity`.
