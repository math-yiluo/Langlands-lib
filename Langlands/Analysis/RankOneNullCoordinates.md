# The weak radial operator in null coordinates

`rankOneNullQuadratic` is \(q=uv+y^2\), with wave operator
`rankOneNullWave` equal to \(4\partial_u\partial_v+\partial_y^2\).
In the chart \(u>0\), fixing \(q\) gives \(v=(q-y^2)/u\). The
coordinate Jacobian for \(v\mapsto q\) at fixed \(u,y\) contributes
the factor \(1/u\) in the orbit average.

The computation starts with a product test
\(\eta(u)\zeta(y)\varphi(q)\). The chain rule gives the radial term
\(\eta\zeta(4q\varphi''+6\varphi')\) and three terms that differentiate
the orbit profiles. Integration with \(1/u\) kills the
\(\eta'\) and \(\zeta''\) terms by the endpoint conditions. The
\(y\zeta'\) term subtracts \(4\varphi'\) times the orbit mass by
integration by parts.

`integral_rankOneNullWave_eq_rankOneRadialTranspose` gives
\(4q\varphi''+2\varphi'\) times the product of the two orbit-profile
integrals. This is the test operator in `RankOneRadialBoundary`.
The proof is the direct coordinate calculation for the
three-dimensional split rank-one quadratic form.
