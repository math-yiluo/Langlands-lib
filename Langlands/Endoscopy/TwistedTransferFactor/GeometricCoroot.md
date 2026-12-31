# Integral kernel and dual image in geometric pinned coordinates

`GeometricCorootStatement` identifies the kernel of the [geometric projection](GeometricProjection.md) from the torus of a split pinning with the integral span of its coroots. On complex dual points, pullback along this projection is injective and its image consists exactly of the characters trivial on that span.

Let $G$ be a connected reductive group over a field $F$, with affine structure morphism, and $K$ a separable closure. Choose a split pinning of $G_K$ with torus $T$ and root datum $P$. For every integral linear map $\pi:X_*(T)\to\pi_1(G)$ satisfying `IsGeometricProjection` for the pinned inclusion, the equality is
$$\ker\pi=\mathbf Z P^\vee.$$
In particular the quotient retains torsion. This extends the [maximal torus calculation](../LocalDuality/MaximalTorusQuotient.md) to pinned tori over the separable closure without any descent hypothesis on $T$.

With [points](ZCentreLattice.md) interpreted as homomorphisms into $\mathbf C^\times$, a dual torus point $t$ has the form $z\circ\pi$ for a unique $z$ precisely when $t(y)=1$ throughout the coroot span. The assertion concerns complex points and includes no choice of matrix realization.

## Sources

- `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, Construction 11.3.1 and Definition 11.3.2 p. 427. The kernel calculation transports the integral presentation along a geometric conjugation. The dual description is the universal property of a quotient.
- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 45–46, proof of Lemma 4.4.C, for the application to central coordinates in a pinned torus.
