# Comparing the periods of an elliptic power and its root

`ellipticPeriodDifference` subtracts the covering class period at $x^n$ from the ordinary class period at $x$. Both periods use the same window on the ordinary determinant-norm-one quotient and the same quotient measure.

`tendsto_ellipticPeriodDifference` proves that this difference tends to zero if $x^n$ is regular elliptic, the tests form a `kpJointSplitPair`, the archimedean operators satisfy `MatchesSplitScalar`, and the period measure is compatible with the given two-sided Haar measure and counting measure. The windows are compact and eventually contain each point along a countably generated filter.

This is the elliptic application of `tendsto_rationalClassPeriod`. The root is regular elliptic by `kpTrace_elliptic_of_power`, so its orbit is closed and its rational centralizer quotient is compact. Use `kpTrace_linear_measures` once at this root. `coveringClassPeriod_eq_ordinary` realizes the second period on exactly the same class by the compactly supported test `powerOrbitExtension`. Apply the exhaustion theorem to both tests. Their limits have the same centralizer volume, and `SplitPowerComparison.integral_eq` identifies the remaining orbital integrals using a sufficiently large finite set of places and its orbit measures. This argument compares one root at a time.
