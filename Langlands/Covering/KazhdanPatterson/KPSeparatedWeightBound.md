# Bounds on Levi weights for separated elements

Let $G=\mathrm{GL}_{r+1}(F)$ for a nonarchimedean local field of characteristic zero. Write $s$ for the semisimple part of $g\in G$. For a compact subset $S$ of $G$, `kpSemisimpleWindow g S` is the image in $G_s\backslash G$ of the set of $y$ such that $y^{-1}gy\in S$.

`kpSemisimpleWindow_isCompact_closure` proves that this image has compact closure. Indeed $s=P(g)$ for a polynomial $P$ over $F$. Thus the conjugates of $s$ in question lie in the compact set obtained by intersecting $P(S)$ with the matrices of determinant $\det s$. This intersection lies in $G$. The semisimple orbit map on the quotient is a closed embedding by separability of the minimal polynomial and the closed orbit theorem. Its inverse image of that compact set contains the closure of the window.

For $g$ in a Levi subgroup $M$ with $G_s\subseteq M$, any left $M$-invariant and right integral-subgroup-invariant complex weight descends to a continuous function on $G_s\backslash G$. Right invariance gives local constancy since the integral subgroup is open. Consequently `KPLeviClass.Separated.weight_bound` bounds its norm whenever $y^{-1}gy\in S$. `Separated.integrable_weighted` applies the bound with $S$ the topological support of a compactly supported function and deduces weighted integrability on $G_g\backslash G$ from unweighted integrability for the same measure.

These are internal consequences of Jordan decomposition and the topology of semisimple orbits for use in the comparison of weighted orbital integrals.
