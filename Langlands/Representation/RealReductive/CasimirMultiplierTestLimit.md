# Weak convergence of the Casimir multiplier on smooth tests

`tendsto_integral_casimirMultiplierTestAction_mul` proves convergence
against every continuous probe when the profile radii tend to zero
and profile integrals tend to evaluation at zero against continuous
functions of time.

On one compact-Casimir eigenspace, a continuous linear functional on
\(L^2\) commutes with the wave average. Its value on the wave is
continuous in time, so the profile limit gives the value at zero,
where the wave is the identity. A finite eigenspace expansion gives
the same convergence for every bi-\(K\)-finite test function.

The support bound gives one compact Cartan tube containing the input
and all sufficiently late outputs. Restricting the probe to this tube
makes it square integrable and leaves the relevant integrals equal.
`l2IntegralProbe` represents this integral as a complex linear
functional on \(L^2\) by using the conjugate of the probe in the inner
product.
