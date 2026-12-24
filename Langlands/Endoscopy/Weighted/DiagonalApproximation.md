# Approximation at the twisted branch

Take a diagonal pencil $P$ of deck order $n$ over $K/k$ and unramified
series coordinates $E$ for a local quotient $\pi$ over $F$. Suppose the
homomorphism $d$ from the deck group to the local diagram group sends the
multiplier at the twisted branch to the projection of the chosen Frobenius.
`localPoint` evaluates a tuple of sections by expanding its first chart at
this branch, embedding the series into the separable closure of $F$, and
taking these as values of the homogeneous generators.

`RegularData.eventually_approximate` uses the regular split and elliptic
auxiliary data of `DiagonalRegularSections`. Assume the diagram actions match
up to Levi Weyl elements, $n>1$, $[K:k]>2$, and $n|D.I|<|k|$. For each
precision $N+1$ and all sufficiently large section degrees, every integral
regular local parameter and every representative $X$ admit sections with the
following properties.

* They obey the degree, equivariance, marked values and open conditions of
  `OpenSections` for the full ambient discriminant.
* Their local point is twisted rational.
* The differences between its basic invariant values and those of $X$ have
  additive valuation at least $N+1$.

## Proof

Each element of the finite quotient comes from a power of the chosen
Frobenius, so linearity for the deck group implies linearity for the local
action. For a compatible tuple of sections, the coefficient of each order at
the twisted branch transforms by the deck multiplier, by
`frobenius_atOrder`. Applying the coefficient map to the matrix equation of
compatibility yields `rational_localPoint` by `UnramifiedSeries.rational_iff_coeff`.

Conversely the invariant point of $X$ is integral by evaluation of invariant
polynomials and rational by `rational_of_parameter`. Expand its generators
using `UnramifiedSeries.exists_series`. The first $N+1$ coefficients satisfy
exactly the twisted jet equation. Any tuple realizing them has the required
valuation bound by `valuation_of_coeff_eq`. Interpolation applies uniformly
to these jets, so the degree threshold is independent of the chosen parameter.
