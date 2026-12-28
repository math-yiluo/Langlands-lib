# Scaling Lie tests into the group kernel

`GroupKernelStatement` gives the kernel comparison in the proof of Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), Proposition V.3, pp. 63–64. It uses the [Lie kernel](TruncatedKernel.md) and the [exponential chart](ExpChart.md) with their common measure conventions. It keeps track of the factor between group Haar measure and self-dual Lie measure.

Let $G$ be affine and locally of finite type over a characteristic-zero nonarchimedean local field $F$. Take a unitary additive character, a kernel $P$ with normalization $N$, and any chart $e$ satisfying `IsTraceChart N e`. For two Schwartz–Bruhat tests $f,f'$ on $\mathfrak g(F)$ there is a neighborhood of $0$ in $F$ such that for every nonzero $s$ in that neighborhood one can take Schwartz–Bruhat tests $\varphi,\varphi'$ on $G(F)$ with the following properties.

* Both scaled functions $X\mapsto f(s^{-1}X),f'(s^{-1}X)$ vanish outside the source of $e$. On the source, $\varphi(eX)=f(s^{-1}X)$ and similarly for the primed tests. Both group tests vanish outside the target. This is `ChartExtension` for each pair.
* For every $x\in G(F)$ the bilinear `groupKernel` satisfies
$$
 \int_{G(F)}\varphi(y)\varphi'(x^{-1}yx)\,dg(y)
   = c\int_{\mathfrak g(F)} f(X)f'(\operatorname{Ad}(x^{-1})X)\,dX,
 \qquad c=a|s|_F^{\dim_F\mathfrak g}.
$$
Here $dg=P.dg$, $dX=P.dx$, $a=N.a$, and the absolute value is residue normalized. Waldspurger's dilation parameter is $\lambda=s^{-1}$.
* For any subgroup $A$ acting trivially on the Lie algebra, the left side evaluated at any representatives of $A\backslash G(F)$ integrates over any region $U$ against any quotient measure $\nu$ to $c$ times `truncatedKernel` with the same data. The equality is pointwise before integration, so no measurability of the chosen section is required.

The last assertion is an equality of Lean integrals. It makes no additional convergence claim for arbitrary $U,\nu$. For the compact truncations of [TruncatedKernel](TruncatedKernel.md) the Lie quotient kernel is integrable on the truncation. The comparison precedes the asymptotic expansion and identification of its constant term.
