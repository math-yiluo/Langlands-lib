# Whittaker tests from filtrations in a second chart

This is an internal criterion for the ordinary regular coefficient used in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, Appendix D.4, p. 189. It
combines the finite orbit geometry of `GermModel.OrbitFiber` with the
filtration method of `Generic.OrdinaryFiltrationStatement`.

`PolarFiltration` records the part of a filtration needed here. The symmetric
nondegenerate pairing gives the annihilator $B$ of a compact open additive
subgroup $P$. For every nonzero scalar $t$ the preimage of $tB$ under the
linear tangent map $d$ must be $tP+\ker d$. There is a sequence of nonzero
scalars tending to zero. For any distribution and dimension, a unit orbit
patch on the associated translated dual cells, together with the chart
volume identity for all conjugates near zero, must give `WhittakerLattices`
for the specified character, point and measures. This last implication is
part of the filtration input, as in the classical filtration statements.

`GermFiltrationStatement` starts with a character germ on a finite orbit
fiber and a chosen regular index. A topological group isomorphism and an
equivariant continuous linear equivalence identify the two actions,
Whittaker data, forms, group and additive measures and the chosen regular
distribution. The two charts agree near zero in these coordinates. The
second group is second countable, and its chart has the stated conjugated
volume identity. Assume the original germ has unit patches on dual cells
for every matching lattice and contracting sequence, conditional on a
continuous-at-the-point local orbit section in the second space. Here
matching means the preimage identity at $t=1$ in the second space, with the
lattice in the first space obtained by inverse image.

A polar filtration in the second space then supplies `WhittakerLattices`
for the original germ. If the group measure is regular and right invariant
and the Whittaker functionals for each occurrence have multiplicity at most
one, the corresponding regular coefficient is one when a nonzero
functional exists and zero otherwise.
