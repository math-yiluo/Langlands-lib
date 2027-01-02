# The regularized inverse real gamma factor

For $N=0,1$ write $r_N(z)=\Gamma((z+N)/2)/\Gamma((z+N+1)/2)$ as in
`realGammaFactor`. In the inverse normalizing factor of Arthur, *On the
Fourier transforms of weighted orbital integrals*, §2, (r.8), p. 172,
the pole of $r_0$ is first removed by multiplying by $z$. Waldspurger,
*La formule des traces locale tordue*, §1.10, pp. 22–23, gives these two
possible shifts in the real case.

`inverseRealGamma` uses the recurrence to define the inverse by
$r_1(z)/2$ for $N=0$ and $(z+1)r_2(z)/2$ for $N=1$. The definition allows
all natural shifts, but `InverseGammaStatement` concerns only $N\le1$.
On $\operatorname{Re}z\ge-1/2$ it asserts analyticity, agreement with the
reciprocal of $z r_0(z)$ or $r_1(z)$ wherever the corresponding gamma
expressions are regular, and a uniform bound $C(1+|z|)$.

For real $a,b$ the function $f(t)=\operatorname{inverseRealGamma}(N,i(a+bt))$
is smooth and obeys, at every real $t$,

$$|f^{(j)}(t)|\le j!\, C(2+|a+bt|)\,[2(1+|b|)]^j.$$

This is the gamma contribution to the scalar derivative bound used by
`CoefficientRayStatement`. It follows from the beta integral with first
argument of real part at least $1/4$, and Cauchy's estimate on a disk of
radius $1/(2(1+|b|))$ in the line parameter. No assertion about the
remaining factors or the parameter dependence of scalar constants is needed.
