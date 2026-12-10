# Unnormalized presentation from regularized segment-pair coefficients

`DiscreteSeriesSegmentPairContinuationFor` concerns a Weyl permutation with
one inversion \((i,j)\). Write \(d(t)\) for `segmentPairRegularizer D r s (t i - t j)`,
the low boundary product from the scalar calculation associated with
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, p. 625.
Assume the scalar factor \(D\) is entire and nonzero in the open right
half-plane. Given an existing unnormalized presentation with admissible
target blocks, entire continuations of the integrals multiplied by \(d(t)\)
give an unnormalized presentation with denominator exactly \(d\).
The scalar continuations are for each fixed input at exponent zero,
transported by `changeExponents`, and each evaluation at a product \(mk\)
of a target Levi element and a compact element.

`discreteSeriesSegmentPairContinuation` takes an inversion cone deep enough
for both the defining integral and the scalar agreement, and deep enough
that every argument of \(D\) has positive real part. On this cone, the
inverse of the target inducing character converts the continued integral
at \(mk\) to a compact chart coefficient. If \(U\) is the original
presentation, the coefficient is \(d(t)/U.\mathrm{den}(t)\) times its chart
numerator. `MeromorphicFamily.exists_of_compactChartContinuation` constructs
the desired numerator from these entire coefficients. Dividing by \(d(t)\)
recovers \(U\)'s value on the cone, so the resulting presentation satisfies
the same intertwining integral there.
