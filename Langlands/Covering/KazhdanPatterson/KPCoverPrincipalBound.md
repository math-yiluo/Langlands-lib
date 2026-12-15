# Growth of principal averages on a cover

Take a characteristic-zero nonarchimedean local field $F$ with residue cardinality $q$ and let $d=r+1$. Let $p$ be the projection of a central cocycle extension of $\mathrm{GL}_d(F)$ by $\mu_n(F)$ with $n\ne 0$ in $F$, local splitting data and Haar measure $\nu$. Write $K_j$ for the ordinary principal subgroup of level $j$ and $J_j=S\cap p^{-1}(K_j)$ for an open subgroup $S$ on which $p$ is injective.

Theorem `kpCoverPrincipalBound` proves `KPCoverPrincipalBoundStatement`. Given $B\ge 0$, there is $C\ge 0$ such that for every such $S$, for all sufficiently large $m$ and every complex function $\theta$ integrable on $J_{2m}$ with $|\theta(g)|\Delta(p(g))\le B$ wherever $g\in J_{2m}$ and $p(g)$ is regular semisimple, one has

$$
\int_{J_{2m}} |\theta(g)|\,d\nu(g)\le \nu(J_{2m}) C q^{md(d-1)}.
$$

The estimate transports `PrincipalLayer.principalWeyl` through the local splitting. Use `kpLocalSheetMeasure` to choose Haar measure $\mu$ on the ordinary group agreeing with $\nu$ on a sheet around the identity. The lemma `PrincipalLayer.eventually_map_upstairs` proves that projection sends the restriction of $\nu$ on $J_j$ to the restriction of $\mu$ on $K_j$ for sufficiently large $j$. Indeed $p(S)$ contains $K_j$ by cofinality, while injectivity on $S$ and openness of projection put $J_j$ inside the sheet by `PrincipalLayer.eventually_mem`.

Almost every point projects to a regular semisimple element. Bound the integrand by $B$ times the projected reciprocal Weyl factor, then use the restricted measure identity and exact ordinary integral formula. Only the threshold for the restricted measure identity depends on $S$.
