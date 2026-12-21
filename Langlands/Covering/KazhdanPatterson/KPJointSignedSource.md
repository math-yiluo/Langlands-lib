# The ordinary correlations in the signed source

`jointCorrelationSource` is the ordinary test `kpJointArchTest` expressed on the product of the completion groups. This is the fully averaged correlation of a smooth compact kernel. It is a joint spherical test by `fullAverage_spherical`.

For the two test functions attached to a split pair, `signedJointSource_eq` identifies the signed source pointwise with the first `jointCorrelationSource` plus the coefficient times the second. Although the signed construction includes an initial compact average at the distinguished place, that average has no effect after the full two-sided average.

The proof tests the identity against continuous coefficients invariant under the full compact subgroup on both sides. Such functions are invariant at the distinguished place by `compact_mem`. The pairing formula for the signed kernel and `integral_biAverage_mul` give equality of the pairings before the full average. `integral_fullAverage_mul` retains them after averaging. Now the difference of the fully averaged expressions is continuous, compactly supported and bi-invariant, so its conjugate is an allowed coefficient. The resulting integral of the squared absolute value is zero. Positivity of Haar measure on open sets gives equality at every point.

This is a compatibility of the two averaging constructions, needed to use individual correlation formulas for signed tests.
