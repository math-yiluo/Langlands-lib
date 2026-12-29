# Proof of the pinned realization of the covered L-group

`pinnedExtension` proves [PinnedExtensionStatement](PinnedExtension.md). It supplies the ordinary
extension needed for the central twisting formula of Kaletha, *Covers of
reductive groups and functoriality*, arXiv 2209.14357v2, (2.6.1) and (2.6.3),
pp. 32–33, by combining the pinned matrix model with the integral coroot
quotient.

## The centre and its action

For any maximal torus in the pinning data, `maximalTorusQuotient` and
`torusFundamental` give a surjection $p:X_*(T)\to\pi_1(G)$ with kernel the
integral coroot span. Pullback of characters is injective because $p$ is
surjective. A character trivial on each coroot gives a linear map to the
additive form of $\mathbb C^\times$ killing the kernel of $p$. Descent of
this linear map yields the inverse on the entire coroot annihilator.

The based action differs from the original Galois action by a Weyl element.
Equivariance of $p$ first identifies the action of the uncorrected element
on a pulled back character. The result is still in the coroot annihilator,
where the Weyl element acts trivially. Thus the correction gives exactly the
pinned action. `MatrixChart.conjugate_center` now computes this action by
conjugation by any matrix lift.

## Topology and extension

`MatrixChart.centreCoordinates` gives an isomorphism to the matrix centre.
Its continuity criterion tests maps from the group used in the chart. To
apply it to both directions of the centre identification, `trivialChart`
keeps the same closed representation of the dual and uses the direct product
with an auxiliary source group acting trivially. The criterion then tests
continuity on each lattice coordinate. Pullback has this property by
evaluation at $p(y)$, and continuity in the reverse direction follows by
choosing a preimage $y$ for each element of $\pi_1(G)$.

`geometricPinning` supplies an initial choice with maximal torus. For each
allowed choice, apply `matrixTriplet` to the identity automorphism and unit
cohomology class. In the resulting closed subgroup of the product, the kernel
of the second projection is the dual, with inverse to its inclusion given on
the kernel by the first coordinate. This kernel is closed since the source
of the Galois homomorphism is Hausdorff. The continuous pinned section makes
the projection a quotient map, hence an open map of topological groups.
These data give `DualExtension` with the specified embedding of the centre.
Applying [`CoveredLGroup.law`](CoveredLGroupProof.md) to each cocycle
gives the twisted multiplication on the ordinary extension’s underlying
space. Its section has factor set $t(q(w),q(v))$. For a transition
cochain $c$, the comparison over $w$ multiplies by the image of
$c(w)$ in the centre of the dual group. The prescribed formula determines it uniquely.

## Sources

T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
