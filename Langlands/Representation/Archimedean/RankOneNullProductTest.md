# Product tests for the positive null chart

`rankOneNullProductTest` transports the product of two compact orbit
profiles \(\eta(u),\zeta(y)\) and a base test \(\phi(Z,q)\) to the
ambient slice by ordinary pullback along the inverse chart.
The test is supported in the image of the orbit box. Its global
value in linear coordinates is
\(\eta(u)\zeta(y)\phi(Z,uv+y^2)\). A nonzero value of this expression
puts the point in the chart image because the product test is
supported inside the coordinate domain.

`exists_rankOneNullJacobianTest` takes an ambient test supported in
that image and expresses it as a normalized chart test. Its proof
pulls the test back, multiplies by the positive Jacobian \(1/u\),
and uses the inverse Jacobian in normalized chart transport to
recover the original test. This gives the weighted test needed to
evaluate an ambient differential operator through the quotient
distribution.
