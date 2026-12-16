# The scalar identity for joint adelic tests

For the rank-two cover with twist zero and even degree, `kpJointFiniteData.scalar_value` proves equality of the joint test values at a rational scalar and at the image in the split-center quotient of the rational lift of its power. The hypotheses are `kpJointFiniteData`, `kpJointFiniteSchwartz`, a finite set with tame complement, a joint spherical test, and archimedean matching operators satisfying `MatchesCenter`. The conclusion concerns evaluation on the norm-one representatives of the two scalar classes.

`kpJointFiniteSchwartz` means that both functions at each finite place are locally constant with compact support. `kpJointFiniteSchwartz_of_selected` verifies this for the families of `KPJointFiniteTest` constructed from Schwartz–Bruhat functions on the selected groups. On the cover the coordinate homeomorphism for each splitting transports both properties, and elsewhere one uses the regularity of the tame units.

## Proof

This is an internal extension of the finite-set scalar identity to the full restricted product. In `scalarLocal` choose a local splitting and transport the covering function back to twisted coordinates. `kpRankTwoScalarCoordinate_finite` identifies the resulting evaluation point with the local scalar lift. `kpFiniteScalarTransfer` then gives the ordinary value as the covering value multiplied by the local absolute value of the covering degree.

`kpRankTwoScalarCoordinate_product` supplies simultaneous coordinates for the rational lift. Their projection is rational, hence has determinant norm one. The covering evaluations have finite multiplicative support by the restricted tensor condition on the weights. The local absolute values equal one off the chosen finite set. Therefore one can separate these factors from the product, and `finite_scale` in `KPRankTwoScalarProduct` gives their product as the inverse of the degree raised to the field degree over the rationals. This is also the factor in `jointTransfer_scalar`. Applying the two norm-one evaluation formulas yields the assertion.
