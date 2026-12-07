# Replacing an adjacent pair of genuine segments

`KPMultisegmentOrdering.exists_flatten_with_adjacent_group` isolates two
adjacent segments in an enumeration as a block. All other blocks contain
one segment. The block index identifies the pair even when another
occurrence has the same segment labels. Updating the enumeration at that
index to any enumeration of the same degree replaces only those two
positions in the concatenated list. The proof uses the list of singleton
blocks before the pair, followed by the pair and the singleton blocks
after it. `KPMultisegmentOrdering.ofFn_flatten` and the list update at
the length of the prefix give the replacement formula.

`KPCuspidalSegment.memberMultiset` is the multiset of rank-indexed
isomorphism classes of a segment's cuspidal members. Its underlying set
is the support of the segment. Its members are distinct by the
injectivity of the member classes along a cuspidal line.

Suppose `A` is weakly equivalent to `E` and `U` has support the union
of the supports of `E` and `B`. If `J` has support their intersection,
`KPCuspidalSegment.segmentScalarProduct_mul_eq_of_union_inter` equates
the small-centre scalar product for `(A, B)` with that for `(J, U)`.
When the intersection is empty,
`KPCuspidalSegment.segmentScalarProduct_mul_eq_of_union_disjoint` gives
the product for `U` alone. Both lemmas assume the invariance of the
reducibility exponent under weak equivalence of the base and use an
element of absolute value less than one. The support equalities
identify the multiset union and intersection because the multisets
have no repetitions. The sum of the union and the intersection equals
the sum of the two original member multisets. Taking products of scalar
values and using `segmentScalarProduct_eq_of_weakEquivalence` replaces
`E` by `A`.

These are the enumeration and scalar identities for the union and
intersection exchange in Kaplan, Lapid, and Zou, Proposition 7.4,
printed p. 1083, and the adjacent-pair argument in Mínguez–Sécherre,
*Représentations banales de GL_m(D)*, §5.7, printed pp. 692–694.
