# Orbital expansion of a compact truncation

`TruncatedWeylStatement` gives a finite Cartan expansion at each fixed truncation. It combines the kernel of Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3, p. 63, with the [Lie algebra Weyl formula](../LieKernel/Weyl.md). The formula is derived before taking an asymptotic expansion in the truncation parameter.

Let $G$ be a connected reductive group as in [TruncatedKernel](TruncatedKernel.md) and use the coherent quotient measures of a kernel $P$ with normalization $N$ as in [Analysis](../LieKernel/Analysis.md). Let $A$ be a closed subgroup of $G(F)$ acting trivially on the Lie algebra, $U$ a compact subset of $A\backslash G(F)$ and $\nu$ a Borel measure there finite on compact sets. For test functions $f,f'$ the function `kernelPair`
$$
(Ax,X)\longmapsto f(X)f'(\operatorname{Ad}(x^{-1})X)
$$
is absolutely integrable for $\nu|_U\otimes dX$, where $dX=P.dx$. If $X$ is regular semisimple, put $T_X=G_X(F)$. On $U\times (T_X\backslash G(F))$ the function `orbitalPair`
$$
(Ax,T_Xg)\longmapsto f(\operatorname{Ad}(g^{-1})X) f'(\operatorname{Ad}((gx)^{-1})X)
$$
is absolutely integrable for $\nu|_U\otimes d\dot g_X$, where $d\dot g_X$ is the given orbit measure.

Write $D(X)$ for `lieDiscriminantFactor`, the square root of the absolute discriminant. The function `truncatedOrbital` is zero off the regular semisimple locus. On that locus its value $B_U(X)$ is the product integral of `orbitalPair` multiplied by $N.b(X)D(X)^2/N.a$. For any choice of Cartan representatives as in `LieKernel.Cartans`, the conclusion `P.WeylSum` says that $B_U$ is absolutely integrable on each chosen Cartan and
$$
 K^U(f,f')=\sum_{\mathfrak t}|W(G,\mathfrak t)|^{-1}\int_{\mathfrak t(F)} B_U(X)\,dX_{\mathfrak t}.
$$
Here $dX_{\mathfrak t}$ is the self-dual Cartan measure. This formula concerns the compact truncation itself. Passing to its constant coefficient and identifying Arthur's weights requires further analysis.
