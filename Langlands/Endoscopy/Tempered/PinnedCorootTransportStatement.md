# Coroot vectors under conjugation and the derived cover

`Langlands.Endoscopy.Tempered.PinnedCorootTransportStatement` is a geometric step for comparing the scalars attached to the splitting with those on the transferred torus in AGIKMS, Appendix D, proof of Lemma D.3.1 (arXiv:2410.13504v3, pp. 186–187). It combines root transport for conjugate tori with root pullback along the simply connected cover of the derived group.

Let $G$ be affine connected reductive over $F$, and let $K$ be a separable closure. Fix an `AlgebraicFundamentalGroup.Choice`, including the maximal torus $T$ and the simply connected derived cover $C$ with map to $G$. Assume $C$ is affine and locally of finite type. Use Galois pinning data for $C$, a point $h\in C(K)$ and an isomorphism $e$ identifying the pinned torus by conjugation by $h$ with the preimage of $T$ over $K$. Take a finite root datum $P$ of $T_K$ in $G_K$.

There is a bijection $f$ from the pinned root indices to those of $P$. The transported pinned character at $j$ is the pullback of $P_{f(j)}$ to the preimage torus. Write $X_j$ and $Y_i$ for the coroot vectors in the pinned and ambient Lie algebras and $\pi$ for the differential of the map $C_K\to G_K$. Then

$$
\pi(\operatorname{Ad}(h)X_j)=Y_{f(j)}.
$$

Consequently for any $K$-bilinear form $B$ on the ambient Lie algebra invariant under the adjoint action of $G_K(K)$, one has $B(\pi X_j,\pi X_j)=B(Y_{f(j)},Y_{f(j)})$. This comparison uses the actual coroot vectors, so it also applies before division by two.
