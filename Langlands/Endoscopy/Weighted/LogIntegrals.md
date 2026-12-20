# A power estimate for integrals of products of logarithms

`LogIntegralsStatement` states a pointwise bound and an integral estimate
motivated by Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2(3), pp. 187–189. Their auxiliary integral uses
$\prod_\omega |\log\|p[a]_\omega(x)\||$. Here the inputs are the norms
as real functions and `logWeight` allows each factor to be signed or
absolute. `logIntegrand` multiplies this product by a complex test.

For a positive tuple $x$ bounded above by $B$, `LogWeightStatement`
bounds the absolute value of the product by
$C(1+\sum_\omega x_\omega^{-\delta})$ for any $\delta>0$. When some
coordinate is at most $t$ the bound gains a factor $t^{\delta/2}$.
For a nonempty tuple one may bound all absolute logarithms using its
minimum $m$ and $B$. The resulting power of $1+|\log m|$ costs at most
$C m^{-\delta/2}$ on $0<m\le B$. If $m\le t$, use
$m^{-\delta/2}\le t^{\delta/2}m^{-\delta}$. An empty product is one
and has no exceptional set.

`PolynomialMinorants K D c B p` requires each measurable component of $p$
on the compact set $K$ to be at most $B$ and at least the norm of a scalar
polynomial of degree at most $D$ whose norm reaches $c>0$ somewhere in $K$.
The polynomial and witness may depend on the component. For a vector
polynomial with the sup norm one may use any such coordinate, enlarging
$K$ to include its witness while extending the test by zero if necessary.

`LogIntegralEstimateStatement` uses arbitrary additive Haar measure on a
finite coordinate space over a proper nontrivially normed ultrametric field.
For any measurable test of norm at most $B$ on $K$ it asserts integrability
on $K$ and bounds the change in integral by $C t^e$ if each pair of
corresponding components agrees or both are at most $t\ge0$. This alternative
holds for ultrametric norms when the vector difference has norm at most $t$.
The exponent depends only on the field and $D$. The constant may also depend
on the finite index types, measure, compact set and bounds $c,B$.

The intended argument uses the uniform negative moment and null set clauses
of `UniformPolynomialMomentStatement`. Outside finitely many null sets all
components are positive. Wherever the products can differ, each tuple has a
coordinate at most $t$, so the second pointwise bound applies to both.
Integrating the individual negative powers gives $e=\delta/2$. This is a
derived estimate. Its statement leaves the reduction of the weighted orbital
integrals to such tests separate, as well as the proof of the estimate.
