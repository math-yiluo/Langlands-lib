# Lifting the central character

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4, p. 327, the extension of a twisted representation begins by choosing an extension of the central character to $Z(H;F)$. `CentralCharacterLiftStatement` supplies the precise compatibility needed for the decomposition $h=z i(g)t^n$ on rational points.

Let $i:G\to H$ be a topological embedding of groups with $H$ nonarchimedean, so the open subgroups form a neighbourhood basis at the identity. Given an admissible irreducible complex representation $\pi$ of $G$, the assertion produces a locally constant character $\chi:Z(H)\to\mathbb C^\times$ satisfying
$$
\pi(g)x=\chi(z)x\quad\text{whenever }i(g)=z\in Z(H).
$$
Injectivity makes each such $g$ central in $G$. In the inner untwisting construction the centres are compared inside the ambient group. Stating compatibility on the intersection also covers embeddings for which only part of $Z(G)$ maps into $Z(H)$.
