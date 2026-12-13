# Cutting off a Casimir eigenfunction coefficient

The map `harishChandraCoefficient` packages the ordinary matrix coefficient
as a complex-linear function of the vector.

Let \(x\) be in a Harish-Chandra module realized on the smooth
\(K\)-finite vectors of a Fréchet representation. For a continuous
complex-linear functional \(F\) and a continuous real-linear map
\(L\colon\mathbb C\to\mathbb C\), consider \(L(F(\pi(g)x))\).
If \(d\pi(\Omega)x=zx\) and \(L(za)=z'L(a)\) for all \(a\), then
near any prescribed compact set a smooth test can agree with this
coefficient and satisfy the Casimir equation with eigenvalue \(z'\).
Taking \(L\) to be complex conjugation gives \(z'=\bar z\).

Smoothness follows from `contMDiff_orbitCoefficientFrechet` in
`SmoothVectorsLie`. A smooth cutoff equal to one on a neighbourhood
of the compact set gives the test. On that neighbourhood the invariant
derivative is computed along \(g\exp(tX)\), where
`hasLieDerivativeFrechet_dπ` identifies the differentiated vector.
Applying this argument twice and summing with real weights agrees with
`lift_casimir`. The scalar hypothesis gives the claimed local equation.
