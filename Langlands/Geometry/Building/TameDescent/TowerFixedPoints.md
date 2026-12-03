# The quotient action on the upper fixed points of a building tower

`KPBuildingAssignment.towerUpperMap` expresses a map into the iterated upper
building in the direct upper building by applying the building comparison for
the tower. When the original map is a tame descent embedding for the transported
relative Galois action, `range_towerUpperMap` identifies the image with the fixed
set of `Gal(L/U)` and `towerUpperMap_smul` gives equivariance along relative
extension of rational points.

Assume the assignment is valid, `U/F` is normal, the actions on `B(G_L)` and
`B(G_U)` are Galois building actions, and the upper embedding is as above.
`towerUpperMap_galois` compares the action of `σ ∈ Gal(L/F)` on the upper fixed
set with the action of its restriction to `U`. Apply semilinear rigidity to the
two composites from `B(G_U)` to `B(G_L)`. They have the same scalar-extended
semilinearity and both are represented by affine maps on the base apartment.
The composite through the lower action is injective and its range is the upper
fixed set. The other composite has image in that set, since conjugation preserves
the kernel of restriction. These properties give equality of the two composites.

If `L/F` is also normal, restriction to `Gal(U/F)` is surjective. A point in
the upper fixed set is fixed by the full action precisely when its preimage is
fixed by the lower action. Given a lower tame descent embedding of factor one
for this lower action, `range_towerDescentMap` identifies the range of the
composite with the full fixed set. This is the iteration of fixed-point descent
in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 12.9.2, printed p. 464.
