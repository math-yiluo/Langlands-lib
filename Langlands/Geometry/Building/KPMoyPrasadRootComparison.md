# Specified Moy–Prasad comparisons on the root blocks

Let \(K=F^{\mathrm{ur}}\). For an indivisible relative root \(a\),
`MoyPrasadRootHom` has domain `rootBlockSubgroup` at depth \(r\) and
target the quotient of the intersections of the depth lattices at
\(r\) and \(s\) with `rootLieSpace`, the weight space for the block
\(U_aU_{2a}\). `UnramifiedMoyPrasadRootComparisonStatement` states
existence and uniqueness for \(0<r\le s\le 2r\), with surjectivity and
kernel the depth-\(s\) block.

`IsMoyPrasadRootHom` specifies the comparison on the actual root block.
For every representative \(j:U_a\to H\) and admissible pair of smooth
models at real depths \(r-n,s-n\), it requires the images of their
scaled Lie lattices at level \(n\) to be the root-block lattices.
It also requires the representative square for `truncatedCongruenceLieHom`
at \(n,2n\) under \(j\) and its differential. Admissibility requires
the integral-point descriptions at the starting depths and the two
level-\(n\) group identifications. The projected map is Proposition
A.5.19 followed by the quotient by the second scaled Lie lattice.

For multipliable \(a\), the specification also gives the value in
every valued unitary chart seeing the doubled root with the indicated
weight coordinates. `moyPrasadLieValue` uses the pair
\((u,v-\lambda u\bar u)\) of KP (C.4.1), where \(\lambda\) has trace
one and maximal valuation. In the Heisenberg chart the differential of
the unitary coordinate map sends this tangent pair to
\((A u,B(v-\lambda u\bar u))\). The term \(H(u,u)\) in the point map
has zero differential at the identity. Lean takes the tangent
vector with these coordinates and applies the differential of
the root inclusion.

The coordinate formula covers the shallow multipliable case. The printed
proof of Theorem 13.5.1 applies Proposition C.5.1 at depth \(r-n\).
For a multipliable root at two depths \(p,q\), that proposition gives
the simultaneous shift under \(q\le 2p\). For the diagonal \(p=q=r-n\)
this asks for \(r-n\ge0\), which is impossible for \(0<r<1\) and
integer \(n\ge1\). For other pairs, \(s-r\) can exceed every integer
\(n\le r\). The specification therefore applies the congruence formula
when the models have the required congruence subgroups and uses (C.4.1)
throughout the multipliable range. In the overlap it requires agreement
of these prescriptions.

The coordinate product law in KP Lemma C.4.2 has a central correction
in the depth-\(2r\) central lattice, so the coordinates give an additive
map modulo depth \(s\). The coordinate lattices are the Lie lattices of
the block models by §C.4.5 and §C.5.4. A change of weighted charts has a
linear part on the vector and central coordinates and may have a
quadratic correction in the central coordinate. It preserves the
pure depth-\(r\) subgroup. In corrected coordinates, points of that
subgroup with zero central coordinate have images with central
coordinate at depth \(2r\) or deeper. This is the bound needed for the
correction to vanish in the comparison. For non-multipliable roots,
the vector models of §C.2 and Proposition C.5.1 provide the congruence
description for real starting depths.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Construction 2.9.16, Proposition A.5.19, §C.2, (C.4.1), Lemma C.4.2,
§C.4.5, Proposition C.5.1, §C.5.4 and the proof of Theorem 13.5.1.
The corrections of 1 November 2024 have no entry for Theorem 13.5.1.
