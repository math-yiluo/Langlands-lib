# Comparison of the two embeddings of the dual centre

`DiagramCentreStatement` compares the centre chart with the embedding obtained from the pinned torus. It gives a unique factorization of the former through the latter and characterizes [centre compatibility](DiagramOmega.md) by agreement of evaluations on the image of the connected twisted centralizer. In particular, a centre chart given by the pinned embedding is compatible.

Fix a matching [diagram](GeometricTerms.md) over a nonarchimedean local field of characteristic zero, a [dual chart](DualChart.md) $C$ and a [centre chart](Omega.md) $Z$ for the same matrix model. Write $T$ for the pinned torus over the algebraic closure, $I$ for the torus presenting the connected twisted centralizer, $i:I\to G$ for its inclusion and $j:I_{\bar F}\to T$ for the diagram map. For any [geometric projection](GeometricProjection.md) $\pi:X_*(T)\to\pi_1(G)$ the induced map $q$ from cocharacters of $I$ satisfies
$$q(y)=\pi(j_*y).$$
Let $B=\operatorname{Hom}(\pi_1(G),\mathbf C^\times)$ and $k=C.j_G\circ\pi^*$, where $\pi^*$ denotes precomposition. There is a unique group homomorphism $r:B\to B$ such that $k\circ r=Z.j$. It is injective, and `CentreCompatible` is equivalent to
$$r(z)(q(y))=z(q(y))\qquad(z\in B,\ y\in X_*(I_{\bar F})).$$
Taking the identity for $r$ suffices when $k=Z.j$. This is a comparison on complex points. It leaves open whether arbitrary coordinates agree on that image, and the action condition `ChartAction` is separate.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 45–46, Lemma 4.4.C and its proof. The factorization compares two coordinate choices for the dual centre in the restriction argument.
- `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, Construction 11.3.1 and Lemma 11.3.6 pp. 427–428 for the cocharacter quotient and its functoriality.
