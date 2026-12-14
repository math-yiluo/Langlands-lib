# Simultaneous factorization of compactly supported orbital integrands

Let $G$ be the adelic general linear group of determinant norm one in positive rank. Fix $\delta\in G$, let $A$ be its centralizer, and let $H_v$ be the centralizer of $\delta_v$ in $L_v=\mathrm{GL}_r(K_v)$.

`HasKPOrbitTensor hr δ u F` requires compact support of $u$ on $A\backslash G$, measurability of each $F_v$ on $H_v\backslash L_v$, and the following formula for all sufficiently large finite sets $S$ of places and all adelic matrices $x$ integral with integral inverse outside $S$,

$$
u([N(x)]) = \prod_{v\in S} F_v([x_v]).
$$

Here $N$ removes the split scalar to give determinant norm one. The eventual quantifier uses inclusion of finite sets.

Assume $G$ Hausdorff and locally compact and the local groups Hausdorff, locally compact and second countable with their Borel measurable structures. Let $\mu$ be a right-invariant measure on $A\backslash G$ finite on compact sets, and $\nu_v$ quotient measures compatible with two-sided Haar measures on $L_v$ and $H_v$. `HasKPOrbitTensor.pair` gives, for two such pairs $(u,F)$ and $(w,D)$ and every sufficiently large $S$, a common scalar $m$ such that

$$
\int u\,d\mu = m\prod_{v\in S}\int F_v\,d\nu_v,\qquad
\int w\,d\mu = m\prod_{v\in S}\int D_v\,d\nu_v.
$$

The scalar can depend on $S$. The formula uses Lean's Bochner integral convention and makes no assertion of integrability.

The proof applies `kpAdelicOrbitTail_of_isCompact` to the union of the two closed supports. It restricts the measure to the resulting set of classes without changing either integral. On these classes the product formulas apply because the representatives before normalization are integral away from $S$. The normalization factors are central, so passage to the local left quotients removes them. Now `hasKPOrbitProjection_adelic` and `HasKPOrbitProjection.factor` supply a single scalar on the restricted measure. This is the measure step in the comparison of the two geometric terms.
