# The least scalar modulus in a common-end ladder

The common-end ladder of length \(k\) on the cuspidal line of \(\Delta\)
has rows \([b-i,b]\) for \(0 \leq i < k\). Set \(d\) to the rank of the
cuspidal base and \(x\) to the weak class at coordinate \(b\).
`KPCuspidalSegment.commonEndLadderPrefixWord` lists the weak classes of
the members before the final member in each row, in row order.

`commonEndLadder_word_multiset` expresses the multiset of the full
cuspidal word as the prefix multiset plus \(k\) copies of \(x\).
`commonEndLadder_hasScalarCut` gives the scalar cut for these two
multisets at rank \(kd\) when the local absolute value of \(a\) is
less than one. The cut is computed on the canonical lift of \(a^n I\).

The word identity uses `cuspidalWord_eq_flatten` and
`endingAt_last_memberWeakClass` to write the word of each row as its
prefix followed by \(x\). Induction on the list of prefixes collects
the singletons in the multiset. The strict decrease of the scalar
modulus along each row comes from `memberScalarNorm_strictAnti`.
Consequently, a prefix entry has larger modulus than \(x\).
All entries have rank \(d>0\), and `kpWeakClassScalarValue_ne_zero`
gives positive modulus at \(x\).
