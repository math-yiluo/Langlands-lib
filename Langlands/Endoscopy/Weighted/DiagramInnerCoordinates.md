# The inner covering lattice of a Lie diagram

`DiagramInnerData.diagram` writes the intermediate lattice of a Lie
diagram in the pinned coordinates of the inner form $p$. This construction
uses the integral isomorphism $i$ supplied by `DiagramInnerData.inner`.
It does not require an equality of based root data for the two lattices.

`maps` replaces $f$ by $f i^{-1}$ and $e_2$ by $i e_2$. Thus $f e_2$
is unchanged and `table` keeps all the original root rows and their
multipliers. `lattice` replaces $e$ by $e i^{-1}$ and $h$ by $i h$.
This preserves the image of $e$ and the map $h^{-1}e_2$ on the second
cover. The latter equality allows the same group morphism to serve as
the second derived cover. `transport` retains the lift and the five
Weyl elements because the factors of $i$ cancel in the transport laws.

`barred_coordinates` proves that the endoscopic coordinate map remains
unchanged over every coefficient field. For the actual barred point,
`inner_point` then applies the pairing comparison of
`DiagramInnerClassProof.point_diagramToralPoint`. Evaluating the point
on pulled-back characters agrees with using the new map $i h$ on
cocharacters.
