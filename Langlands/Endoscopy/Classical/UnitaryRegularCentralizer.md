# A regular cocharacter of the signed unitary group

`SignedUnitary.regular d` assigns to index $i$ the integer $d-1-2i$ for
zero-based indices. Reversal negates this weight, and successive weights
differ by two. This formula gives a cocharacter of the split diagonal in
both parities, including an empty or a singleton index set.

Over a quadratic field extension with nontrivial automorphism, the splitting
of `SignedUnitary` carries the base change of the dynamic centralizer into
the diagonal torus of the general linear group. Indeed, after applying
`split_cocharacter`, distinct weights make all weight blocks singletons.
Consequently any two sections of the centralizer commute. One can check
this after pulling the test scheme back to the quadratic cover and descend
the equality by faithful flatness.

The split diagonal lies in the centralizer, so this commutativity gives one
inclusion in `regular_centralizer_eq`. The other holds because the regular
cocharacter factors through the diagonal. The genericity criterion of
`RationalCocharacterRealization` then gives `generic_regular` under the
affineness hypothesis. Finally `exists_split_weights` lifts a cocharacter
in the centralizer, after splitting, through the represented general linear
diagonal and takes its integer coordinates. This step only identifies the
weights over the splitting field.
