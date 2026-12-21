# Diagonal block cocharacters in the split classical groups

`BlockWeights.diagonal` is a cocharacter of the split torus with coordinates
indexed by a finite set of hyperbolic pairs. A function `f` assigns a signed
block index or no index to each pair. For decreasing positive integral weights
$d$ and a signed permutation $v$, the exponent at an assigned coordinate
is the signed weight of the image block, with the additional sign from
`f`. An unassigned coordinate has exponent zero. The same assignment is
used for all three cocharacters in the middle frame of a product of lifts.

The theorems `symplectic`, `evenOrthogonal` and `oddOrthogonal` prove
`RationalWeyl.BlockPairings` for the diagonal torus of the symplectic
matrix group and the identity tori of the two orthogonal matrix groups.
They use `SymplecticMatrix.exists_coord_of_mem_roots` and the two
orthogonal `mem_roots_iff` theorems, passing to identity components by
`roots_identityTorus`.

In coordinates a root is the difference of two signed weights or, for
odd orthogonal groups, possibly a single signed weight. A signed weight
restricts to zero or to a signed single block value. Two terms in the
same block give a multiple of that block value, possibly zero or twice
the value. Terms in different blocks give the sum or difference label,
up to sign. These formulas hold uniformly in the weights and permutation,
so one label and one multiplier work at all three positions.

This computes the pairing input of `RationalWeyl.eq_comp` for the split
matrix models in the reduction of AGIKMS, arXiv:2410.13504v3, §2.3 p. 41.
It does not choose representatives or identify the integration measures.
