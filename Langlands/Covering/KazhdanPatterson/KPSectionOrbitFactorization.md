# A common product formula for orbital integrals

Fix a regular semisimple rational matrix $x$ in positive rank, a finite set
$S$ of finite places and compatible geometric measures on the determinant
norm one group. Let $T$ include the places in $S$ and all infinite places.

`kpSectionOrbitFactorization` proves `KPSectionOrbitFactorization` for the
orbital measure. It supplies nonzero regular right invariant quotient measures
$\nu_w$ at $w\in T$ and a scalar $a$. Suppose that on representatives of the
orbital quotient the function $F$ is the product of local quotient functions
$f_w$ for $w\in T$ times the indicator of integrality of the conjugate outside
$T$. Then

$$
\int F = a\prod_{w\in T}\left(D_w(y)\int f_w\,d\nu_w\right).
$$

Here $D_w(y)$ denotes `kpTracePlaceWeyl` for any regular semisimple rational
matrix $y$ with Weyl support contained in $S$. All quotient spaces still use
$x$. In particular, one can use the same measures and scalar for two different
choices of $y$. No nonvanishing assertion about $a$ is needed for the formula.

This result retains the common factors in the argument for
`kpTraceOrbitProducts.integral_eq`. Apply `kpTraceSplitOrbit` with local Haar
measures and compatible quotient measures, using commutativity of the regular
centralizers. The complementary integral is fixed because the indicator only
depends on places outside the finite list. Extend the local family from the
enumeration of $T$ and use `kpTracePlaces_prod` to index the product by places.
Finally `kpTracePlaces_weyl` inserts the Weyl factors, whose product is one.
