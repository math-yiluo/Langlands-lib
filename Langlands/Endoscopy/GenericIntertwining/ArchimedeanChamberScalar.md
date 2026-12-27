# The spectral scalar as a quotient of chamber products

AGIKMS v3, §1.7 and §§2.1–2.3, compares normalized intertwining operators by multiplying the local corrections along a reduced decomposition. This module gives a finite product calculation for the split comparisons of [ArchimedeanSplitGallery](ArchimedeanSplitGallery.md). It separates the reciprocal $L$-factors from the measure and pinning constants. The convention for the inverse factors comes from the normalization in §1.7 and Appendix A.6.

## A chamber identity

Write $P_i$ and $P_j$ for the positive directions of any two labels of a finite root arrangement, and $I=P_i\setminus P_j$. For a function $f$ with values in a commutative group, `prod_crossing_ratios` gives
$$\prod_{\alpha\in I}\frac{f(\alpha)}{f(-\alpha)}=
\frac{\prod_{\alpha\in P_i}f(\alpha)}{\prod_{\alpha\in P_j}f(\alpha)}.$$
Negation bijects $I$ with $P_j\setminus P_i$ because each chamber takes exactly one orientation of each root. The proof reindexes the denominator and cancels the common positive directions. A bijection $P_i\to P_j$ preserving $f$ therefore makes the product one.

## Application to the split correction

For a wall spectrum $L$ let $p_L(z)$ be `WallSpectrum.plus`, the product over its list of grades $(n,b)$ of the entire reciprocal $L$-factor of $b$ at $1+nz$, counted with multiplicity. `ratioAt_eq` gives the identity $R_L(z)=p_L(z)/p_{L^\vee}(-z)$ in Lean's total field operations. When $\operatorname{Re}z=0$, each term of $p_L(z)$ is nonzero by regularity of the wall block.

For a root spectrum $D$ and purely imaginary $t$ on the split part, set $f(\alpha)=p_{D_\alpha}(t(H_\alpha))$. This gives a unit `plusUnit` for every direction. On roots, $D_{-\alpha}=D_\alpha^\vee$ and $H_{-\alpha}=-H_\alpha$, so `ratioAt_root` identifies the spectral correction with $f(\alpha)/f(-\alpha)$. For arbitrary $q_\alpha\ge0$ and $k_\alpha\in\mathbb C^\times$, `RootSpectrum.splitWeight_prod` multiplies the displayed chamber quotient by $\prod_{\alpha\in I}q_\alpha/k_\alpha$.

`StableAt` asks for a function restricting to a bijection between these two positive systems and preserving the specified reciprocal products at $t$. Under this hypothesis and the same imaginary restriction, `StableAt.splitWeight_prod` leaves exactly the product of $q_\alpha/k_\alpha$. This is a sufficient criterion. Its verification for inducing data and the matching of the measure and pinning constants are distinct issues.
