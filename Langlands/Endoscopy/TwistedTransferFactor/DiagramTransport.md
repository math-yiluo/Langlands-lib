# Transporting the Galois action to the geometric torus

`DiagramTransportStatement` gives equivariance of the [geometric projection](GeometricProjection.md) and of a geometric torus map in the same conjugation diagram. It also descends the latter map to the rational form of the pinned torus.

Let $K$ be a separable closure of $F$ and $G$ a connected reductive group over $F$. Let $T$ be the maximal torus of a split pinning of $G_K$. A `DiagramTransport` consists of a maximal torus $i:S\to G$ over $F$ and an isomorphism $e:S_K\to T$ compatible with conjugation by the specified $x\in G(K)$. The given action $\rho$ on $X_*(T)$ must be transported from $S$ via $e_*$. For every geometric projection $\pi$ one then has
$$\pi(\rho(\sigma)y)=\sigma\pi(y).$$

Take a commutative group scheme $I$ over $F$ and a homomorphism $f:I\to G$ such that conjugating $f_K$ by the same $x$ gives the composite of $j:I_K\to T$ with the pinned inclusion. There is a unique $r:I\to S$ with $i\circ r=f$ and $e\circ r_K=j$. Thus $\rho(\sigma)j_*y=j_*(\sigma y)$. In the application to a [matching diagram](GeometricTerms.md), $I$ presents the connected twisted centralizer. The statement takes the rational torus and its alignment as inputs.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 44–46, torus actions and the restriction to the connected centralizer in Lemma 4.4.C. The rational factorization follows by descent from the common conjugation square.
- `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, Construction 11.3.1 and Lemma 11.3.6 pp. 427–428, the torus presentation and functoriality of the algebraic fundamental group.
