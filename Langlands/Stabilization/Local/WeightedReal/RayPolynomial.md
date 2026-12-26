# Polynomial asymptotics along a ray

This is the one-variable estimate for Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, V.2.3, p. 500, in the proof of
(1). Parametrize a positive ray approaching the origin by $e^{-t}H$ as
$t\to+\infty$.

The real mean value theorem for the exponential on $[-|y|,|y|]$ gives
the bound

$$
\left|\log|e^y-e^{-y}|-\log|2y|\right|\le |y|.
$$

Indeed the quotient of the two arguments in absolute value is the
exponential of some point in that interval for $y\ne 0$. At zero the
two logarithms have equal arguments. Taking $y=e^{-t}x$ with $x\ne0$
therefore approximates the logarithmic factor by $\log|2x|-t$, with
error bounded by $e^{-t}|x|$.

`RayPolynomial f P` means the difference from the complex polynomial
$P(t)$ still tends to zero after multiplication by any complex
polynomial. `factor` uses exponential decay against each monomial.
The relation is closed under addition and multiplication by expanding
the product of two approximations. If $f$ has a finite limit $c$,
the polynomial has the same limit and hence has degree at most zero,
since a nonconstant polynomial has norm tending to infinity.
`RayPolynomial.eval_zero` concludes $P(0)=c$.
