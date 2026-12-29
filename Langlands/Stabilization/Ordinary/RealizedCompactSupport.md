# Compact support modulo the centre for realized ordinary transfer tests

`Langlands.Stabilization.Ordinary.RealizedTests.compactSupport` proves
[`CompactSupportStatement`](RealizedTests.md) for every number field, global
K-group, central torus, character and system of transfer levels. For a finite
set of places $V$ containing all infinite places, assume each central image
`Z.embedAt V j` lies in the corresponding height subgroup `Z.domain V j`.
Then the closure of the nonzero locus of a realized elementary tensor is
covered by the central translates of one compact subset of `Z.Domain V`.

This is a consequence of the support conditions in
[`LocalTestData.componentTests`](../../Endoscopy/Global/LocalTests.md) and
[`InfiniteData.componentTests`](../../Endoscopy/Global/JointTests.md) and the
topology of the [height domain](../Geometric/HeightDomain.md).

## Compact bounds on a component

Fix a tuple $j$ of component indices. By `LocalLabels.geometric_tprod`, a
nonzero value forces every block evaluation to be nonzero. At a finite place
$p$, the local test therefore supplies a compact set $K_p$ into which the
point at $p$ can be moved by a local central element. At infinity the joint
test supplies a compact set $L$ in the entire archimedean product. For each
infinite place $w$, take $K_w$ to be its image under the continuous projection
to $w$. The $w$-coordinate of a central translation into $L$ gives the
required local translation. This argument uses the joint test directly and
requires no factorization of it into functions of individual variables.

The product $K_j=\prod_{v\in V}K_v$ is compact. The coordinate translations
assemble into an element of `Z.Points V` carrying the point into $K_j$.

## Closure and height restriction

Write $H_j$ for the image of `Z.embedAt V j`. Each local central embedding is
a closed embedding on rational points by
[`RationalTest.torus_closedEmbedding`](../../TraceFormula/Ordinary/ComponentLocal.md).
The product map is a closed embedding, so $H_j$ is closed. Consequently
$H_j K_j$ is closed by `IsClosed.mul_right_of_isCompact`. Its inverse image
in the height subgroup contains the nonzero locus on that component, using
the inverse of the translation above. The inclusion of the component in the
disjoint union is open, so every point of the global closed support on this
component belongs to that same inverse image.

By [`OrbitalLift.closed_domain`](../Geometric/LeviOrbitProduct.md), the height
subgroup $D_j$ is closed. The inverse image of $K_j$ under the inclusion of
$D_j$ is thus compact. If $x=h y$ with $x\in D_j$, $h\in H_j$ and $y\in K_j$,
then $y\in D_j$ because $H_j\subseteq D_j$ by hypothesis. This gives a compact
set of representatives inside the height domain. Finally `GlobalKGroup.onto`
makes the set of tuples a quotient of the finite set of global indices.
The union of the images of the compact sets in the disjoint union is therefore
compact and gives `GeometricTests.CompactSupportMod`.
