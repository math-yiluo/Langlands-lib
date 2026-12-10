# Induction of a factorization in the first factor

Normalized parabolic induction is functorial in the block representations.
For a two-block shape, `inducedFirstFactorMap` applies a map to the first
factor and the identity to the second. Its composition law follows from
`inducedBlockMap_comp` by evaluating the two block maps in each slot.

If the composite of successive intertwining maps \(f\) and \(g\) vanishes,
corestrict \(f\) to the invariant kernel of \(g\). Compose the corestriction
and the kernel inclusion with the two directions of an equivalence with a
smooth model of that kernel. Inducing these two maps with the fixed second
factor gives the asserted factorization. This is the induction step that
passes the outer kernel factorization to the product with the shorter Speh
block in Mœglin–Waldspurger I.6.2 (i), printed p. 620.
