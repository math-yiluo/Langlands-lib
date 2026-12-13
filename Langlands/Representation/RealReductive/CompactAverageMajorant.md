# Testing and localizing a compact average bound

These measure-theoretic lemmas support the passage from character bounds to
coefficient estimates in the setting of Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorems 12.23 and 12.26(a), printed pp. 456 and
460–462. They are derived here for general functions. The intended denominator
is the square root of the absolute Weyl discriminant.

## A majorant including singular points

For a nonnegative measurable function $D$ write $d(x)$ for `reciprocal` of
$D(x)$, the reciprocal in the extended nonnegative reals. In particular
$d(x)=\infty$ when $D(x)=0$. Suppose $D(x)|\Theta(x)|\le B$ wherever
$D(x)\ne0$, with $B>0$. Then $|\Theta(x)|\le B d(x)$ everywhere in extended
nonnegative reals. Strict positivity of $B$ makes the bound valid at zeros.

In `test_average_le`, $\mu$ is a left-invariant measure on a measurable group
$H$, $j:K\to H$ is measurable, $\nu$ is a measure on $K$, and both measures
are s-finite. Assume $|a|\le A$, $W\ge0$, and
$\int_K d(j(k)x)\,d\nu(k)\le W(x)$ for almost every $x$. For measurable
$f$ with $|f|W$ integrable the result is

$$
\left|\int_H \left(\int_K a(k) f(j(k)^{-1}x)\,d\nu(k)\right)
 \Theta(x)\,d\mu(x)\right|
 \le AB\int_H |f(x)|W(x)\,d\mu(x).
$$

The complex integrals use Lean's total Bochner integral. This inequality
alone makes no assertion of their integrability. Bound their norms first,
then use Tonelli on the measurable nonnegative majorant with factors
$AB|f(j(k)^{-1}x)|$ and $d(x)$. For fixed $k$ substitute $x=j(k)y$ using
left invariance, exchange the integrals again and apply the assumed bound.

## Localization

`pointwise_of_test` takes continuous $T$ and continuous nonnegative $W$ on
a space with locally finite Borel measure positive on nonempty open sets.
Suppose every open neighborhood of $x$ supports a continuous nonnegative
compactly supported test $\varphi$ with $\varphi(x)=1$ satisfying
$|\int \varphi T|\le\int \varphi W$. Then $|T(x)|\le W(x)$. Otherwise
$\langle T(x),T(y)\rangle_{\mathbb R}>|T(x)|W(y)$ on a neighborhood of $x$.
Multiplying the difference by the corresponding test gives a nonnegative
continuous integrable function strictly positive at $x$. Its integral is
positive, contradicting Cauchy–Schwarz and the test inequality.
