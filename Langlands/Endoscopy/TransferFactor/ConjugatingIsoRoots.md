# Transporting roots and coroots from the pinned torus

`Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsStatement` fixes a connected
reductive group $G$ over $F$, with affineness and local finite type instances, a
separable closure $K$, pinning data `d` and a maximal torus $i:T\to G$. Write
$\bar T$ for the pinned torus over $K$. Suppose $h\in G(K)$ and
$e:\bar T\simeq T_K$ satisfy `IsConjugatingIso d i h e`, so that on $K$-points
$e$ acts by conjugation by $h$ under the given inclusions.

For any finite-indexed root datum $P$ satisfying `IsRootDatumOf` for $i_K$, the
statement asserts a bijection $f$ from the pinned root indices to those of $P$.
For every pinned root $\alpha_j$, the corresponding root of $P$ is
$\alpha_j\circ e^{-1}$ (`transportedRoot d e j`) and the corresponding coroot is
$e\circ\alpha_j^\vee$. The isomorphism need not respect a Galois action.

## Origin

The assertion spells out the identification in Langlands and Shelstad,
*On the definition of transfer factors* (1987), §2.3, PDF pp. 11–13
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
The splitting cocycle uses the positive roots transported by $h$ and products
of the corresponding coroot values. The comparison is derived from functoriality
under isomorphisms of groups with maximal tori. Agreement on points determines
the maps from the split torus over the infinite field $K$. Conjugation then
identifies the adjoint weights and transports their normalizer reflections,
which determine the corresponding coroots via the lattice pairing. This formulation
also covers positive characteristic. The module states the comparison.
