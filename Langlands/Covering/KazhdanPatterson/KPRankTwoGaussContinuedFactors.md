# The Gauss comparison with continued complex Jacquet factors

This form of the comparison in Kazhdan and Patterson, *Metaplectic forms*, §II.3,
pp. 129–134, separates the analytic continuation of the complex factors from the
calculation in the half-plane of absolute convergence.

`GaussContinuedFamilies` records a diagonal character presentation with angular and
exponential parameters $k_p,e_p$ at each complex place. It includes a flat family
$f_p$ whose starting vector is nonzero and finite under the unitary group. The supplied
entire function $J_p$ agrees with the scaled Jacquet integral on the complex dominant
region and is nonzero at $e_p$. The product `factor` of $J_p(e_p+\nu)$ is therefore
entire and nonzero at $\nu=0$. Existence of these data is a hypothesis here.

The complex presentation of the root-power Hecke character gives its exponent as
$n(e_{p,0}-e_{p,1})$. The absolute value of the same character gives its real part as
$n(\sigma-1)$. Cancelling $n$ shows that the gap at each place has positive real part
when $\sigma+\operatorname{Re}(\nu_0-\nu_1)>1$, as used in
`gaussContinuedFamilies_dominant`.

For $\sigma+\operatorname{Re}(\nu_0-\nu_1)>3/2$,
`gaussContinuedJacquetSum_eq_normTwist` identifies the deformed Jacquet sum divided by
`inverseEulerProduct` at the shifted root with the measured finite expansion constant
times `factor` times the norm-twisted Gauss series. For each rational class the complex
calculation extracts the torus weight and a common nonzero Weyl weight including the
Haar Jacobian. Dominance allows replacement of the remaining integrals by $J_p$.
Taking the common factors outside the sum cancels the Weyl weight against its inverse
from `gaussFlatFiniteWhittakerCoefficient_eq_normTwist`.
