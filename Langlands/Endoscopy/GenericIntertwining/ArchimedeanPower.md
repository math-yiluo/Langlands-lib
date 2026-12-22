# Integrable differences of power kernels

The rank-one reduction in AGIKMS, arXiv:2410.13504v3, §2.6, pp. 52–53, calls for the split calculation over both archimedean fields. The Bruhat change of variables of §2.7, Proposition 2.7.3, motivates the kernel in this estimate. Write $d$ for the real dimension of a normed field $F$ and $\mu$ for additive Haar measure. `PowerKernel K a` requires a measurable complex function, multiplicative away from zero, equal to $1$ and differentiable over the reals at $1$, with $|K(x)|=\|x\|^a$ for $x\ne0$.

For $a>-d$, the radial bound makes $K$ locally integrable. If also $a\le0$, then for continuous integrable $f$, the integral of $K(x)f(b-x)$ converges absolutely at every $b$. On the closed unit ball use continuity of the second factor and outside use $|K(x)|\le1$.

`integrable_difference` proves that for $-d<a<1-d$ and any $t\in F$, the translate difference $K(x)-K(x-t)$ is integrable. Indeed, as $x$ tends to infinity, differentiability at $1$ gives

$$|K(x)|\,|1-K(1-t/x)|=O(\|x\|^{a-1}).$$

Polar integration of this bound outside the unit ball reduces to integrating $r^{d+a-2}$ from $1$ to infinity. On compact sets both translates are integrable. For a Tate kernel with $a=d(\Re s-1)$ this argument gives $0<\Re s<1/d$.

`coefficient` applies `Pairing.regularized_convolution` on this strip. The assumed Fourier density is a scalar multiple of a second power kernel. Its continuity off zero follows from continuity at $1$ and multiplicativity. The result evaluates the regularized Fourier coefficient of the convolution at every nonzero frequency where the chosen character difference is nonzero.
