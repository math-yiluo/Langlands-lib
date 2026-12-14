# Restriction of finite tests

`KPFiniteTestRestrictionStatement` concerns unitary actions $\pi$ and $R$ of a group $G$ on Hilbert spaces $E$ and $F$ with an isometric intertwiner $j:E\to F$. Let $P$ and $P'$ be the orthogonal projections onto the vectors fixed by a subgroup $K$ on the two spaces. Assume $P$ is nonzero. A second group acts on $E$ by bounded operators $\sigma(h)$ commuting with $\pi$. Suppose $L$ on $E$ commutes with $\pi$ and $L'$ on $F$ satisfies $L'j=jL$.

Take a finite family of locally profinite groups with the topological hypotheses in the statement, Haar measures and homomorphisms to $G$. Both actions have continuous local orbits. On $E$, distinct local actions commute, $P$ commutes with each, and at each place the occurrences of a specified irreducible admissible model $\rho_v$ separate bounded operators.

For a tuple of Schwartz–Bruhat functions $f$, form $T(f)$ on $F$ by applying $P'$, then $L'$, then the product of the integrated local tests in the order of `Finset.univ.toList`. The compression $j^*T(f)j$ equals the corresponding `localProd` of the Hecke endomorphisms of the models on $E$, composed on the right with $LP$. If all $T(f)$ are trace class, there exists a nonzero bounded $Z$ on $E$ commuting with $\sigma$ for which $ZL$ is trace class.

This is the passage from ambient adelic tests to a trace on one summand. It uses the compatibility of fixed vectors and integration with intertwiners, and the nonvanishing of the product of smooth rank-one local idempotents after a commuting nonzero projection.
