# Signed permutations on indivisible restrictions

For the common action in the comparison of Mœglin–Waldspurger I.6.3(13),
`DiagramRootSymmetry` uses a group acting on cocharacters and preserving
the indivisible restrictions. Its positive half is fixed independently
of the torus chart. The action need not preserve this half.

The indivisible restrictions form a finite set since they are in the
image of the original roots. Precomposition with the inverse action
permutes this set and commutes with negation, giving a `RootOrientation`.
Its sign tests failure of positivity after precomposition with the
forward action. Its backward permutation takes the positive member
of that pair of roots.

For a chart preserving restrictions and gauges following this positive
half, `rootIndex` reindexes the selected coordinates by these positive
roots. Whenever a chart automorphism and a group element act equally on
cocharacters, `rootIndex_neg` identifies their inversion tests and
`rootIndex_back` intertwines their backward permutations. The proofs
use `selectedRoot_inverts` and `selectedRoot_back`, respectively.
