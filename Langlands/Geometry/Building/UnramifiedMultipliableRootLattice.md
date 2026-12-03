# The tangent lattice of a multipliable root block

For the building data of a connected reductive group with a maximal split
torus and an integer-valued valuation, suppose \(a\) and \(2a\) are both
relative roots. The opposite-factor pairing lets `multipliableRootCocharacter`
choose an integral cocharacter \(\nu\) with \(\langle 2a,\nu\rangle=2\).
Bilinearity gives \(\langle a,\nu\rangle=1\).
In the doubled root group, the valuation of \(2a\) is twice the valuation of
\(a\). At nonnegative constant depth \(t\), this identifies the intersection
of \(U_{a,x,t}U_{2a,x,t}\) with \(U_{2a}\) as \(U_{2a,x,t}\).

`mem_map_lieLattice_iff_multipliableRoot` works over the maximal unramified
field of a nonarchimedean local field. For a multipliable relative root, take
affine subgroups representing \(U_a\) and \(U_{2a}\), a supplied commutator
pairing with affine quotient, and a smooth model of \(U_a\) whose integral
points map onto the block at depth \(t\ge 0\). The ambient group is smooth
and affine, with no higher multiples \(na\) for \(n\ge3\). The image of the
model's Lie lattice under the root inclusion differential consists of the
sums of the quotient point-to-Lie vectors from \(U_{a,x,t}\) and the vector
root point-to-Lie vectors from \(U_{2a,x,t}\).

Choose a Heisenberg normal form with weight coordinates. Conjugation by the
chosen cocharacter \(\nu\) evaluated on a unit preserves both depth factors and
scales the chart coordinates by weights one and two. Evaluating it on
powers of a uniformizer gives points arbitrarily deep in the \(a\)-filtration,
so a nonzero multiple of every vector coordinate occurs among integral
points. The doubled root has no higher multiples and its depth subgroup
has a full coordinate lattice. This gives the central lattice in the
Heisenberg chart comparison.

The comparison describes each integral tangent by the vector coordinate
of an integral point and the central coordinate of an integral doubled-root
point. In a block factorization the second factor has vector coordinate
zero, so the first coordinate may be read from the ordinary depth subgroup.
The weight calculation of `HeisenbergLieWeights` identifies the differential
of the first coordinate with the intrinsic quotient point-to-Lie map. The
vector coordinates of the doubled root identify the differential of the
second coordinate with the intrinsic vector root map. The same coordinate
description verifies that each sum of these two point vectors comes from
the Lie lattice.
