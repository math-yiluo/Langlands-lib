# Proof of the matrix congruence neighborhood basis

`Langlands.GeneralLinear.matrixCongruenceNeighborhoodBasis` proves
[`MatrixCongruenceNeighborhoodBasisStatement`](MatrixCongruenceNeighborhoodBasisStatement.md),
the compact open matrix congruence subgroups
\(K_r = \mathrm{Id}_n + \mathfrak p_F^r M_n(\mathcal O_F)\) of David Renard,
*Représentations des groupes réductifs p-adiques*, V.1, printed p. 104. The
universe parameter is kept and no hypothesis is added.

## Route

The proof does not work with matrices directly. It transports the
congruence levels of an integral model of the general linear group scheme to
the matrix group.

1. Let \(G\) be
   `Langlands.GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)`,
   which is affine, and let \(M\) be its standard integral model
   `Langlands.GroupScheme.GeneralLinear.standardIntegralModel 𝒪[F] F (Fin n)`
   over the valuation ring. Give the rational points of \(G\) the canonical
   topology `rationalPointTopology F G.X`.
2. `Langlands.GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F`
   is an isomorphism of topological groups \(e\) from these rational points to
   `Langlands.GeneralLinear n F`.
3. For each positive depth \(r\), the image under \(e\) of the congruence
   level `M.congruenceSubgroupAt r` is exactly the set \(K_r\) of the
   statement. Both inclusions are the two directions of
   `Langlands.GroupScheme.GeneralLinear.standardCongruenceMatrixEntry`, which
   characterizes membership in that level by the entries of the matrix of a
   point: each entry of \(A - \mathrm{Id}\) comes from \(\mathfrak p_F^r\).
4. `Langlands.GroupScheme.LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof`,
   applied to \(G\) and \(M\), says that every level is compact and open and
   that every identity neighborhood of the rational points contains a level.

## The two conclusions

*Subgroup, compact, open.* The subgroup required at depth \(r\) is the image
of `M.congruenceSubgroupAt r` under \(e\) as a monoid homomorphism; its
carrier is \(K_r\) by step 3. The continuous map \(e\) takes the compact level
to a compact set, and the homeomorphism \(e\) takes the open level to an open
set.

*Neighborhood basis.* The basis property is checked through
`Filter.hasBasis_iff`. If \(U\) is a neighborhood of the identity matrix, its
preimage under \(e\) is a neighborhood of the identity, because \(e\) is
continuous and sends \(1\) to \(1\). Step 4 gives a level inside the preimage,
and its image \(K_r\) lies in \(U\). Conversely, \(K_r\) is open and contains
the identity matrix, the image of the identity point, so every set
containing \(K_r\) is a neighborhood of the identity.
