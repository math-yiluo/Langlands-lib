# Restriction from the dual pullback to the dual kernel torus

`DualRestrictionStatement` gives a unique homomorphism $\rho$ on the dual pullback quotient with $\rho([x,y])=\pi(k_H(x))$, where $\pi$ is the z-extension projection to $\widehat Z_1$. It is a quotient map of topological spaces and intertwines the Weil action with the dual Galois action. The second torus embeds by $y\mapsto[1,y]$ and its image is exactly the kernel of $\rho$.

Use an endoscopic matrix datum and a z-pair homomorphism with the dual realization of `ZProjection` over a separable closure $K/F$. The upstairs dual group is closed in its general linear group. The action of the splitting on its centre must agree with the action from $\sigma:W\to\operatorname{Gal}(K/F)$ as in `ZPair.RespectsGalois`. The smaller torus $i$ has image in the kernel of the endoscopic projection, equal to its own centralizer there. The two `DualSection` data have a common action on this smaller torus. Write $B,C$ for the two commutative groups carrying the larger torus actions, in auxiliary and original order. The topology on the quotient is induced by the projection from $B\times C$. Only the topologies of the two groups and the topological embeddings specified by the sections are needed here.

`DualSection.onKernel` composes the auxiliary embedding $k_H$ with `ZPair.project`. `DualSection.Restricts` prescribes this value on representatives of the quotient by $(\iota_H(t)^{-1},\iota_G(t))$. This is the point model of the sequence dual to $1\to Z_1\to T_1\to T\to1$ in the comparison of embeddings. The assertion concerns the given matrix realizations and the explicit quotient. It does not construct the sections or identify the quotient by a calculation of character lattices.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 21–23 for the projection to the dual kernel torus, §4.4 pp. 42–45 for the pullback and quotient, and §5.1 p. 54 for the exact sequence of tori. The quotient topology and exactness in this model are derived from these maps and the centralizer hypotheses.
