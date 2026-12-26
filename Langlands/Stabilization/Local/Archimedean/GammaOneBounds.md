# Uniform bounds for the derivatives of $\Gamma_1$

The one-variable factor in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, IX.5.4 (5), printed p. 1070 (PDF p. 510), is
$\Gamma_1$. We use `gammaOneReg` from `GammaOne`, with the value at zero
understood by holomorphic extension. The poles are the nonzero integers.

`GammaOneBoundsStatement` gives the following estimate. For every real $B$,
$\delta>0$ and $n\in\mathbb N$, there is a real $C$ such that

$$
 |\Gamma_1^{(n)}(s)|\le C
 \quad\text{if}\quad |\Re s|\le B,\qquad
 |s-k|\ge\delta\quad(k\in\mathbb Z\setminus\{0\}).
$$

Here `iteratedDeriv` takes complex derivatives, including the function
itself for $n=0$. Complex distance permits $\Re s$ to cross a nonzero
integer as long as $s$ stays away from that pole. This form is useful for
applying Cauchy's estimate on circles.

In particular, for every compact $K\subset\mathbb R$ disjoint from the
nonzero integers, the function is holomorphic at each point of $K+i\mathbb R$,
and each derivative is bounded on that whole set. Taking $K=\{0\}$ gives
the assertion on the imaginary axis. The hypotheses allow disconnected
compact sets. Compactness separates $K$ from the closed set of nonzero
integers by a positive distance.

## Origin of the estimate

Use the absolutely summable digamma difference in `GammaOneSeries` for
$z=1+s/2$ and $w=(1+s)/2$. The two denominators $a+m$, for $a=z,w$ and
$m\ge0$, satisfy $2(a+m)=s+2m+j$ with $j=2,1$ respectively. Thus

$$
 |a+m|\ge\delta/2,\qquad
 m+1\le |a+m|+(B+1)/2.
$$

Consequently both reciprocal norms are bounded by
$(1+(B+1)/\delta)/(m+1)$. The summand
$(w+m)^{-1}-(z+m)^{-1}$ is one half the product of those reciprocals,
so the bound for the sum is independent of the imaginary part. Combining
it with the same estimate at $-s$ and dividing by four gives the result
for $n=0$. A circle of radius $\delta/2$ uses the bound with parameters
$B+\delta/2$ and $\delta/2$, and Cauchy's inequality supplies all orders.

This is the individual factor estimate in (5). The assertion there for
the span of products also involves several variables and possible
cancellations among the summands.
