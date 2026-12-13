# Differentiating a full chamber expansion

For an expansion with finitely many leading exponents, `hasSum_splitDerivative`
identifies the sum of the differentiated terms at any interior point where
the given function has the indicated directional derivative. The compact
arguments stay fixed. For a direction $Y$ the polynomial $p_\nu$ becomes
$$
  \partial_Y p_\nu + (\nu(Y)-\rho(Y))p_\nu.
$$
This is the split-action calculation used in comparing coefficient exponents
with ordinary coinvariants in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
IV.2.5, pp. 79–80. Here the normalized expansion includes the factor
$\exp((\nu-\rho)(T))$.

`directional` sums the coordinate partial derivatives weighted by the
coordinates of $Y$. The monomial formula for each partial derivative shows
that every coefficient of degree at least the original total degree vanishes.
Induction on polynomials identifies evaluation of the directional derivative
with differentiation after substitution along an affine line.

On the line $T+tY$, absorb the constant exponential factor into the
one-variable polynomial `affineRayPolynomial`. The active frequencies have
bounded imaginary parts since each exponent differs from a leading exponent
by a real form. Absolute convergence on the open chamber therefore allows
`polynomialExponentialLineDerivative` to differentiate the series at zero.
Uniqueness of the derivative identifies its value. Terms at inactive
exponents have zero polynomials and contribute zero after differentiation.
