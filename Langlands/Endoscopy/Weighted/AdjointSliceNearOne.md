# Adjoint translates of a transversal slice by rational points near the identity

Let $F$ be a nonarchimedean local field and $G$ a smooth affine group
scheme over $F$, with rational Lie algebra $\mathfrak g$ (`Space G`, with
its module topology) and rational points $G(F)$ (`rationalPoints G`, with
the topology `rationalPointTopology F G.X` of the affine scheme
$G$). Let $y\in\mathfrak g$ and let $V\subseteq\mathfrak g$ be a linear
subspace with $y\in V$ that is **transversal** at $y$:
$$V+[\mathfrak g,y]=\mathfrak g .$$

`Langlands.Endoscopy.Weighted.RationalLie.adjointSlice_nhds_one` proves
that for every neighbourhood $M$ of $y$ in $\mathfrak g$ and every
neighbourhood $P$ of the identity in $G(F)$, the set
$$\{\operatorname{Ad}(g)\,v \;:\; g\in P,\ v\in V\cap M\}$$
is a neighbourhood of $y$.

This strengthens the statement `AdjointSliceStatement` of
`Langlands.Endoscopy.Weighted.AdjointSliceNeighbourhood`, proved as
`adjointSlice`, in which $g$ ranges over all of $G(F)$.

## Proof

The proof is that of `adjointSlice`, with the localized slice lemma
`Langlands.GroupScheme.Lie.exists_open_sliceImage_nhds_of_one_mem` in place
of `exists_open_sliceImage_nhds`.

Choose a basis of $V$ and let $B$ be the matrix of the inclusion
$V\subseteq\mathfrak g$ in the finite coordinates of $\mathfrak g$, and
$t_0$ the coordinate vector of $y$. Let $\rho$ be the adjoint matrix
representation `Lie.adjointRepresentation`. Its differential sends a Lie
element $\xi$ to the matrix of $\operatorname{ad}\xi$
(`Lie.adjointKernelDifferential_mulVec`). Since
$-[\xi,y]=[y,\xi]$ ranges over the image of $\operatorname{ad} y$,
transversality of $V$ says that every vector is
$\rho(\xi)(Bt_0)+Bt'$, which is the hypothesis of the slice lemma. The set
$N$ of coordinate vectors $t$ with $Bt\in M$ is a neighbourhood of $t_0$.

Choose an open $P_0\subseteq P$ containing the identity. The topology on
$G(F)$ is induced from the affine evaluation topology on base-valued points
along `rationalPointEquiv`, so the corresponding set $P'$ of base-valued
points is open for that topology, hence for `schemePointTopology` by
`schemePointTopology_eq_affine`. The identification
`AffineWeil.sectionsCoeffEquiv`, which carries the group structure, agrees
with the inverse of `rationalPointEquiv` on underlying morphisms, so
$P'$ contains the identity.

The field $F$ carries a complete nontrivially normed field structure with
its given topology (`LocalGalois.localNormedField`,
`LocalGalois.localNormedField_complete`). The slice lemma gives an open
$U\subseteq F^d$ containing the coordinates of $y$ such that each vector of
$U$ is $\rho(g)(Bt)$ with $g\in P'$ and $t\in N$. Its preimage under the
continuous coordinate map is the required neighbourhood: for $z$ in it,
$z=\operatorname{Ad}(g)v$ with $v\in V\cap M$ the vector with coordinates
$Bt$ and $g\in P_0\subseteq P$, by `Lie.adjointRepresentation_affineAction`.
