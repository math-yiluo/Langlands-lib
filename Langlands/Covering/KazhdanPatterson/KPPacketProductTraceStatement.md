# Product trace for prescribed outside models

`KPPacketProductTraceStatement` gives the individual trace formula in the family of genuine discrete summands sharing the outside models of a fixed genuine discrete summand $V$. The number field data allow arbitrary twist and positive rank. Sharing means admitting the same irreducible admissible isotypic model on the twisted local cover in a splitting topology compatible with the original local cover.

There is a finite set $S_0$ of finite places depending on $V$. For every finite $S\supseteq S_0$ and every genuine discrete summand $X$ sharing the models of $V$ off $S$, one can choose an irreducible subspace $W$ for the pure archimedean subgroup in $X$. It works for all compatible splitting data, Haar measures and irreducible admissible isotypic models $\tau_p$ for $X$ at $p\in S$.

Let $\pi$ denote the action via the finite part of the restricted product. The outside level projection $P$ fixes the subspace invariant under families in the lifted levels with identity coordinates at $S$. This projection is nonzero. Suppose $L$ on $X$ is bounded, commutes with $\pi$, and preserves $W$ with trace class restriction $Y$. For Schwartz–Bruhat functions $f_p$ on the twisted covers at $S$, let $Z$ be the product of the selected local operators, in `Finset.univ.toList` order, composed with $LP$. The operators use the inverse local equivalences to insert the twisted groups into the restricted product. The statement supplies the norm and continuity conditions for `localProd` and asserts that $Z$ is trace class with

$$
\operatorname{tr}(Z)=\left(\prod_{p\in S}\Theta_{\tau_p}(f_p)\right)\operatorname{tr}(Y).
$$

This is the specialization of `KPSummandProductTraceStatement` using the uniform spherical models and the genuine archimedean factor. It makes no assertion about summability over $X$ or a comparison with a linear group.
