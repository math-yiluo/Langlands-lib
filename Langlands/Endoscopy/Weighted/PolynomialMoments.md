# Uniform negative moments from a single polynomial value

`PolynomialMomentsStatement` states three auxiliary results for estimating the
integrals of logarithms in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.2(3), pp. 187–188. See also the use of estimates in
II.1.5, p. 196 and II.4.7, p. 307. The reciprocal parametrization and the
averaging argument below give a derived route to the analytic bound.

* `ReciprocalLineStatement` starts with a polynomial of total degree at most
  $d$ over a field and a point $y$ with $p(y)\ne 0$. In every direction $x$,
  $s^d p(y+s^{-1}x)$ for $s\ne0$ is represented by a polynomial of degree
  exactly $d$ and leading coefficient $p(y)$. Reflecting the coefficients of
  $p(y+t x)$ with respect to $d$ gives this polynomial even when its input
  has degree strictly less than $d$.
* `RadialAverageStatement` works over a proper nontrivially normed
  ultrametric field $F$, with arbitrary additive Haar measures $\nu$ on $F$
  and $\mu$ on the finite coordinate space. If the integral of the measurable
  nonnegative extended function $f(y+s^{-1}x)$ over $S=\{s:\|s\|=1\}$ is
  at most $M$ for every $x$, then $\int_K f\,d\mu\le C M$, uniformly in
  $y\in K$ for compact $K$. Indeed the compact open set $S$ has positive
  finite measure. The changes of variables $x\mapsto y+s^{-1}x$ preserve
  Haar measure since the linear part preserves the compact unit ball.
  Integrating over the compact set of all $s(z-y)$ for $s\in S$ and
  $z,y\in K$ and interchanging integrals suggests the constant given by
  its measure divided by $\nu(S)$.
* `UniformPolynomialMomentStatement` chooses $\delta>0$ for the field and
  degree bound alone. For any finite coordinate space with additive Haar
  measure, compact $K$, and $c>0$, the integral on $K$ of $\|p\|^{-\delta}$
  is uniformly bounded over all such $p$ with $\|p(y)\|\ge c$ somewhere on
  $K$. Each such polynomial is also nonzero almost everywhere on the whole
  space. The latter assertion matters because Lean takes the negative real
  power of zero here to be zero.

For the integral estimate one can apply `Langlands.Analysis.polynomialNegativePower`
to the reciprocal polynomial divided by $p(y)$, using leading coefficient
bound one. On $S$ the cost of undoing the division is at most
$c^{-\delta}$. For the null set assertion the indicator of the zero set
has integral zero on each reciprocal line by finiteness of the roots.
The same averaging bound on a countable compact exhaustion adjoining $y$
then suffices. This file states the three results and does not prove them.
