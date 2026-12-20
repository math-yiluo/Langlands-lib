# Uniform negative moments by reciprocal lines

`Langlands.Endoscopy.Weighted.polynomialMoments` proves the three clauses of
[`PolynomialMomentsStatement`](PolynomialMoments.md). These are auxiliary
estimates for the logarithmic integrals discussed there. The key is that a
single value $p(y)\ne 0$ supplies the leading coefficient in every direction.

## Restriction and reflection

Over any field, `reciprocalLine` substitutes $y_i+T x_i$ for each variable to
form $r(T)=p(y+Tx)$. Each monomial of exponent vector $e$ contributes degree
at most $\sum_i e_i$, so $\deg r\le d$ when the total degree of $p$ is at
most $d$. In `Polynomial.reflect d r`, the coefficient in position $d$ is
$r(0)=p(y)$ and all coefficients above $d$ vanish. Thus the reflected
polynomial $q$ has degree exactly $d$, even if the restriction is constant.
Applying `Polynomial.eval₂_reflect_mul_pow` to $q$ and reflecting twice gives

$$q(s)=s^d p(y+s^{-1}x)\qquad(s\ne 0).$$

## The averaging constant

Let $F$ be a proper nontrivially normed ultrametric field, $V=F^\iota$ for a
finite index type, and $\nu,\mu$ additive Haar measures on $F,V$ respectively.
The sphere $S=\{s\in F:\|s\|=1\}$ is compact and open and contains $1$.
Hence $0<\nu(S)<\infty$. For $s\in S$, the linear map $x\mapsto s^{-1}x$
pushes $\mu$ forward to an additive Haar measure with the same mass on the
closed unit ball, a compact neighborhood of zero. `Measure.addHaarMeasure_unique`
identifies the two measures. Translation then shows that
$T_{y,s}(x)=y+s^{-1}x$ preserves $\mu$.

For compact $K\subset V$, `radialAverage` uses the compact image

$$D=\{s(z-y):s\in S,\ z,y\in K\}.$$

It contains $T_{y,s}^{-1}(K)$ for every $y\in K$ and $s\in S$. For a
measurable extended nonnegative function $f$, change variables, enlarge the
domain to $D$, and apply Tonelli to obtain

$$\nu(S)\int_K f\,d\mu
  \le \int_D\int_S f(T_{y,s}(x))\,d\nu(s)\,d\mu(x)
  \le \mu(D)M,$$

where $M$ bounds every inner integral. Division gives the finite multiplier
$A=\mu(D)/\nu(S)$ independent of $y$ and $f$.

## Global nonvanishing

For a fixed direction $x$, the zeros on $S$ lie among the finitely many
roots of the nonzero $q$ above. Additive Haar measure on $F$ gives them
measure zero. Since evaluation and the radial map are measurable,
`Measure.ae_ae_comm` gives, for almost every $s$ in $S$,
$p(T_{y,s}(x))\ne 0$ for $\mu$-almost every $x$ in **all of** $V$. Choose
one such $s$ using $\nu(S)>0$. Pushing forward by $T_{y,s}$ proves the
claim for $\mu$ on $V$. This separate argument matters because Lean's real
power gives $0^{-\delta}=0$ for $\delta>0$.

## Uniformity of the exponent

`uniformPolynomialMoment` fixes $\nu$ to be `Measure.addHaar` on $F$. It
applies `Langlands.Analysis.polynomialNegativePower` in degree $d$ with
leading coefficient norm at least one. This gives $\delta>0$ and a finite
bound $M$ on $S$ before choosing $\iota,\mu,K$ or $c$.

Given $y\in K$ with $\|a\|=\|p(y)\|\ge c>0$, form the monic polynomial
$b=a^{-1}q$ in each direction. On $S$ we have
$\|p(T_{y,s}(x))\|=\|a\|\,\|b(s)\|$. Multiplicativity of real powers on
nonnegative bases and $\|a\|^{-\delta}\le c^{-\delta}$ bound the integral
along each line by $c^{-\delta}M$. Radial averaging gives the desired
uniform bound $A(c^{-\delta}M)$ on $K$.
