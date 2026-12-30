# Support of the common Weyl representative

The relative positions in the lower horizontal comparison of AGIKMS,
Theorem 6.5.1, use a lift exchanging the two moving wings. `Frame.support`
and `Frame.support_inv` calculate the matrix supports of the given
rational representative and its inverse from their action on the split
component. No permutation matrix is chosen.

The cocharacter `grading` is the integral combination of the block
axes with coefficients `FlagRanks.linearValues`. Its composite `scale`
with the Levi inclusion acts on coordinate \(i\) with weight
\(-c\,\mathrm{coarse}(i)-d\,\mathrm{wing}(i)\).
`diagonal_scale` verifies this equality of algebraic morphisms by the
lattice pairing with the coordinate characters. `diagonal_wings` and
`diagonal_direction` give the diagonal cocharacters for the maximal
order and each ranked flag.

The representative sends the combination with coefficients \((c,d)\)
to the one with \((c,-d)\). Reversing twice gives the same rule for
the inverse. The diagonal operation on a coordinate vector gives the
power action over every test algebra. The conjugated power action
therefore forces equality of the corresponding weights at every nonzero
matrix entry. Taking \((0,1)\) reverses the wing. Taking \((1,0)\)
preserves the coarse rank, hence the exponent by the two directions of
the rank comparison. These are the four support tests of the block
comparison.
