# A functional supported at a single Laplace parameter

Write $L_z$ for `heightProfileEval z`. For real functions $u,v$ and a complex function $K$ on a measure space, `heightAxisDensity` is
$$Y(f,x)=\overline{L_{\mathrm i u(x)}(f)\,\overline{L_{\mathrm i v(x)}(f)}\,K(x)}.$$
Suppose that $D_i$ act on the smooth compact profiles by Laplace multipliers $H_i$, that $\sum_i |H_i|^2$ is bounded on the imaginary axis and that the $H_i$ have no common zero at $\mathrm i u(x)$ for almost every $x$.

## Detection

Take finitely many densities $Y_w$ with common $u$ and possibly different $v_w,K_w$, integrable for every profile. Let $L$ be a complex linear functional annihilating the ranges of all $D_i$. Suppose that for profiles with $c L_\zeta(f)=0$ one has
$$|L(f)|^2\le C\left|\sum_w\int Y_w(f,x)\,d\nu(x)\right|.$$
This bound is motivated by Cauchy–Schwarz in a packet norm formula whose separate term contains $cL_\zeta(f)$. If $L(f)$ is nonzero for some $f$, `heightProfileFunctional_detection` shows that $c$ and $L_\zeta(f)$ are nonzero, every $H_i(\zeta)$ vanishes and $L$ is a scalar multiple of $L_\zeta$.

## Proof

Use the iterates of `heightProfileFilter` with the scaling from `exists_heightFilterSymbol_contraction`. They preserve $L$ and the vanishing of the weighted evaluation. With $b$ the filter symbol, each iteration multiplies the density by $\overline{b(\mathrm i u(x))} b(\mathrm i v_w(x))$. Its modulus is strictly below one almost everywhere because the first factor is strictly contractive there and the second has modulus at most one everywhere. The original absolute density dominates all iterates, so dominated convergence and finite summation send the bound to zero. This proves vanishing of $L$ on the kernel of the weighted evaluation.

For $L(f)\ne 0$, apply the kernel conclusion to $D_i f-H_i(\zeta) f$ to get the multiplier equalities. Applying it to $L_\zeta(f)g-L_\zeta(g)f$ for arbitrary $g$ proves proportionality.
