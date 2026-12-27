# Topological Jordan decomposition and geometric conjugators

This auxiliary lemma for Kottwitz (1986), *Stable trace formula: elliptic singular terms*, Proposition 7.1, pp. 385–387, separates the prime-to-residue-characteristic part before treating centralizers. It uses the definition `Langlands.KazhdanPatterson.IsTopologicalJordanDecomposition` and the compact twisted decomposition of `Langlands.Endoscopy.Weighted.TwistedJordan` in the untwisted case.

Let $F$ be a nonarchimedean local field of characteristic zero and residue characteristic $p$. Let $M$ be an integral model of an affine group $G$ locally of finite type. Write $r$ for scalar extension to the separable closure, and $K=r(M(\mathcal O_F))$.

`IntegralJordanStatement` gives $g=su$ for each $g\in M(\mathcal O_F)$ with $s,u$ in the same subgroup, commuting, $s$ of finite order prime to $p$, and $u^{p^n}\to1$. It gives this decomposition also after extension to $F^{\rm sep}$ with the spectral norm topology. For every $x\in G(F^{\rm sep})$,
$$x^{-1}r(g)x\in K\quad\Longleftrightarrow\quad x^{-1}r(s)x\in K\ \text{ and }\ x^{-1}r(u)x\in K.$$
Thus rational integrality of a geometric conjugate passes to the two parts, including when the conjugator itself is defined only over the separable closure.
