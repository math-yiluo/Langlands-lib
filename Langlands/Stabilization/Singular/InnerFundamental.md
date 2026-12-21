# Inner twisting on the character group of the dual centre

Let $E$ be a separable closure of $k$, and let $a,b$ be choices of maximal tori and simply connected derived covers for connected reductive groups $J,G$ over $k$. For an isomorphism $\varphi:J_E\to G_E$, `IsInnerGeometric` means that for each $\sigma\in\operatorname{Gal}(E/k)$, the conjugate ${}^{\sigma}\varphi$ is obtained from $\varphi$ by an inner automorphism from $G(E)$. The conjugate is computed by base change along $\sigma$ and the two canonical descent isomorphisms.

For a torus isomorphism $t:T_{a,E}\to T_{b,E}$, `MatchesTori` says that $\varphi\circ i_a$ and $i_b\circ t$ are conjugate by a point of $G(E)$, where $i_a,i_b$ denote the inclusions. `InnerFundamentalStatement` asserts that for an inner twisting there exists such a matching, and there is a unique Galois-equivariant integral linear equivalence of the two algebraic fundamental groups satisfying
$$
[\nu]\longmapsto[t\circ\nu]
$$
for every matching $t$ and every geometric cocharacter $\nu$ of $T_a$. The quotients by the coroot images are the character groups of the dual centres, including their possible torsion.

This supplies the character-group comparison underlying invariance of the dual-centre data for inner forms in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §3.1 on p. 378 and §9.6 on p. 394. The assertion concerns the Galois modules themselves. Comparing continuous cohomology and Tamagawa factors requires further functoriality.
