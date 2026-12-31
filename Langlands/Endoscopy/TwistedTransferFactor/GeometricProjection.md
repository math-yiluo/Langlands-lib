# Algebraic fundamental group projection in a geometric torus chart

`GeometricProjectionStatement` gives a unique surjection $\pi_j:X_*(T)\to\pi_1(G)$ specified by transport to the chosen presentation for each geometric maximal split torus $j:T\hookrightarrow G_K$ of a connected reductive group over a field $F$ with separable closure $K$. It computes the map from any $F$-torus whose morphism to $G$ factors through $j$ after geometric conjugation.

Write $c$ for the [chosen presentation](../../GroupScheme/AlgebraicFundamentalGroup.md), $i_c$ for its maximal torus and $q_c$ for its cocharacter quotient. The predicate `IsGeometricProjection` on an integral linear map requires
$$\pi_j(y)=q_c(e_*y)$$
for every $g\in G(K)$ and every torus isomorphism $e:T\simeq T_{c,K}$ with $\operatorname{Int}(g)j=i_{c,K}e$. The theorem asserts unique existence for this predicate alone, then gives surjectivity and the following computation for every map satisfying it.

Take an $F$-torus $I$, a homomorphism $f:I\to G$, $x\in G(K)$ and $d:I_K\to T$ such that $\operatorname{Int}(x)f_K=jd$. Then for all $y\in X_*(I_K)$,
$$\operatorname{torusFundamentalMap}(f)(y)=\pi_j(d_*y).$$
The [map on the left](../LocalDuality/TorusRestriction.md) uses the canonical identification with the algebraic fundamental group of $I$. The geometric torus and the factorization need no $F$-descent. Dualizing the formula gives the equality of evaluations used when restricting a dual central point to a diagram torus.

## Sources

- `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, Construction 11.3.1 and Lemma 11.3.6, pp. 427–428. The formulation for an arbitrary geometric chart is derived from canonical comparison of quotient presentations and functoriality.
- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 45–46, proof of Lemma 4.4.C, for the application to restriction of the twisting character.
