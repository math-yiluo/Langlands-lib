# Restriction via the integral fixed group

`jordanUnit` proves [`JordanUnitStatement`](JordanUnit.md), the support
argument of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.4, p. 145. It applies the reduction `jordanUnitOfIntegralFixed` to the
proofs `jordanLogarithm` of `JordanLogarithmStatement`, `integralFixed`
of `IntegralFixedStatement` and `hyperspecialExponential` of
`HyperspecialExponentialStatement`.

`jordanUnitOfIntegralFixed` proves `JordanUnitStatement` from the
logarithm, integral fixed-group and hyperspecial exponential statements,
as follows.

Write $\delta=g\xi$ and let $\alpha$ induce the action of $\xi$.
The logarithm result transfers a prime-to-$p$ exponent of $j(\xi)$ to
$\alpha$. The integral fixed-group statement then gives both the reductive
model $N$ for the connected fixed group $D$ and the fixed coset criterion.
By `jordanSupport`, nonvanishing at $x^{-1}\delta x$ gives
$x^{-1}\alpha(x)\in K$. Applying the criterion to this coset gives
$x\in f(D(F))K$.

On $D(F)$, `jordanSupport` identifies the unit test at $f(x)^{-1}\delta f(x)$
with the indicator of $K$ at $f(x)^{-1}g f(x)$. Write $g=f(d)$ and let
$Y$ be the logarithm of $d$. By `exponentialNaturality`, the exponential
of $\operatorname{Ad}(x^{-1})Y$ is $x^{-1}dx$. Lattice detection for
$N$ followed by $N(\mathcal O_F)=f^{-1}K$ gives the indicator equality.
Lattice detection for the two models directly gives the two tests at $Y$
and its differential image.

The stabilizer maps into the twisted centralizer by the logarithm result.
As $f(x)$ fixes $\xi$, its membership in that centralizer amounts to
$g f(x) g^{-1}=f(x)$. The equalizer of those continuous maps is closed.
