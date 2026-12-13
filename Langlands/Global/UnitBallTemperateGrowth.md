# Uniform mass on unit balls implies temperate growth

`hasTemperateGrowth_of_unitBall` applies to a Borel measure $\mu$ on a finite-dimensional real normed vector space. Assume $\mu(B(y,1))\le C<\infty$ for all $y$. This implies local finiteness. The result is a criterion for the integrability of Schwartz tests against projected counting measures.

Take additive Haar measure $\nu$. The Haar instance of `Measure.HasTemperateGrowth` supplies an integer $k$ for which $f(y)=(1+\|y\|)^{-k}$ is integrable against $\nu$. Use the kernel
$$K(x,y)=\mathbf 1_{\{d(x,y)<1\}} f(y).$$
Integrating its absolute value against $\mu$ in $x$ gives at most $Cf(y)$, hence the kernel is integrable against the product by Fubini's criterion. In the other direction the triangle inequality gives $1+\|y\|\le 2(1+\|x\|)$ on the unit ball about $x$. Therefore
$$\nu(B(0,1))f(x)\le 2^k\int K(x,y)\,d\nu(y).$$
Here Haar invariance makes the volume independent of the center. Dividing by the finite positive ball volume gives a $\mu$-integrable majorant for $f$.
