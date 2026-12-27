# A finite-place factor in the derivative estimates

The products on p. 1228 of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.2, contain a distinguished local factor.
X.7.3, pp. 1231–1233, studies absolute convergence by estimates on traces,
in particular (5)–(8). `PlaceDerivative.Statement` is a derived estimate
for an alternative argument via integrated test derivatives. It applies
to the compact pieces of a product with an integrable finite-place factor.
It gives no assertion that every almost compact function is integrable.

## Normalization

Fix a finite place $p$, a Haar measure $\mu_p$ on the place group, and the
adelic Haar measure used by the normalized discrete model. The away group
consists of adelic points whose component at $p$ is the identity. A single
Haar measure $\nu$ on it makes the map $(y,z)\mapsto i_p(y)z$ transport
$\mu_p\otimes\nu$ to the adelic measure.

## Estimate

`mass` applies the test operator $1-\sum_j X_j^2$ a total of $m$ times,
then takes the norm of the $a$-th derivative at zero in the split height
variable, including the central determinant in `Datum.splitTest`. Write
$D$ for this nonnegative function of the adelic argument. For compact
adelic tests $w,v$ with $w(i_p(y)z)=f(y)v(z)$ on the product, the assertion
is

$$D(w)(i_p(y)z)=|f(y)|D(v)(z).$$

The restriction of $D(v)$ to the away group is integrable. For $f$ in
$L^1(\mu_p)$ this yields

$$\int D(w)=\|f\|_{L^1(\mu_p)}\int D(v)(z)\,d\nu(z).$$

Thus all dependence on the finite-place factor in a family of such
integrals is through its local norm. Both orders and the list of
archimedean directions are arbitrary.
