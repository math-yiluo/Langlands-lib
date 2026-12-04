# Cuspidal support of constituents of binary products

`binaryProductConstituentSupport` adds the two factors' prescribed cuspidal
supports with their multiplicities. For two positive ranks, the isomorphism
`binaryNormalizedProductPositiveIso` identifies the product with the actual
two-block model, and `productConstituentSupport` gives the support sum. If
one rank is zero, `SegmentProductRankZero.finrank_one_of_irreducible` makes
that factor a scalar line and `eq_zero_of_isSupercuspidalSupport` makes its
support empty. The tensor model identifies the product with the other
factor transported along the rank equality. Transitivity of actual
subquotient occurrences then gives the same support formula.
