# Jacobian order in a twisted basis

Goresky–Kottwitz–MacPherson, *Codimensions of root valuation strata*,
Lemma 8.2.1, p. 18, compute the Jacobian valuation after extending
scalars to the splitting ring. The following version separates the
chain rule from the hypothesis on the split Jacobian.

Let $B$ be an ordinary basis and $E$ a twisted basis of period $\ell$.
Write $C(u)$ for `E.matrix B` with shifts $s_i$. Let $f$ be a polynomial
self-map of affine $n$-space over $k$ and $g$ a polynomial map over
$k[[t]]$ satisfying `E.IsTwist B f g`. Thus the coefficients of $g$ after
$t=u^\ell$ give the map $Z\mapsto f(C(u)Z)$.

`TwistedChainRuleStatement` says that for a power series input $x$ the
Jacobian determinant of $g$ at $x$, expanded in $u$, is $J\det C(u)$,
where $J$ is the Jacobian determinant of $f$ evaluated in the ordinary
coordinates of `E.expand x`. Consequently

$$
 \ell\operatorname{ord}_t\det(dg)_x
 = \operatorname{ord}_u J + \sum_i s_i.
$$

Here orders take values in the extended natural numbers.

`TwistedJacobianStatement` assumes in addition that the matrix of $w$ in
$B$ is the reduction of an integral matrix whose $\ell$-th power is the
identity, and that the square of the split Jacobian determinant equals
the product of a finite family of linear forms up to a nonzero scalar.
`formPolynomial` writes each such form in the basis $B$. When `E.expand x`
is in the Cartan stratum of orders $m_i$ for these forms, the assertion is

$$
 2\ell\operatorname{ord}_t\det(dg)_x = \sum_i m_i + \ell c_w,
$$

where $c_w$ is the codimension of the fixed space. This is the integral
version of the valuation formula, with the orders of the forms measured
in the ramified parameter $u$. The split determinant hypothesis is explicit
so that the assertion also applies before specializing to a root system.
