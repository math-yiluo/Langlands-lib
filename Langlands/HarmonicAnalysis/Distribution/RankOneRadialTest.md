# The transverse quadratic operator on rank-one radial tests

`rankOneRadialTransposeTest` is the continuous operator
\(4q\partial_q^2+2\partial_q\) on real test functions of the central
and quadratic coordinates. It differentiates in \(q\) while holding
the central coordinates fixed. After complexification its pointwise
value is `rankOneRadialTranspose` on the corresponding section.

The product rule gives `rankOneRadialTransposeTest_power_succ`.
For a test with a factor \(q^{n+1}\) its image has leading term
\((n+1)(4n+2)q^n g\), with the rest divisible by \(q^{n+1}\).
The coefficient is positive for \(n\ge0\). This is the transverse
order calculation for testing a distribution supported on the wall
\(q=0\).
