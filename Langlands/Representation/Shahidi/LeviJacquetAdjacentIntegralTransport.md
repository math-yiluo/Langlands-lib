# Transport of the second adjacent integral in a coarse exchange

Moving \(A\) past \(BC\) first exchanges \(A,B\) in \((AB)C\) and then
exchanges \(A,C\) in \(B(AC)\). The second flat integral can be written
directly on the permuted target of the first. The two presentations have
equal ambient ranks, with parentheses and summands arranged as prescribed by
the successive stage models.

`firstPastPairSecondPermutation` swaps positions 1 and 2 in the
permuted target of the first integral.
`exists_intertwiningIntegral_of_rankShape_heq` transports the map and its
integral equation by eliminating the equalities of rank, shape, inducing
family, parameters, and permutation. Its rule on sections compares the
values by heterogeneous equality. `firstPastPair_lastIntegral_transport`
applies this rule using the three ordered block sizes, the exchanged families
and parameters, and `blockDiagonalPermutation_lastPair`.
