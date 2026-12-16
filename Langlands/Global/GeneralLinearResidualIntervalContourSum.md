# Reindexing finite sums with a fixed singleton label

The bijection on p. 663 of Mœglin–Waldspurger (1989), §III.6, reorganizes
stationary and residue contributions by marking one interval of the new
partition. This module specializes the bijection of `IntervalContourIndex`
to a fixed label for the moving singleton. The earlier distinguished
singletons are suppressed on both sides.

`intervalLists w` consists of ordered lists of labelled intervals whose
expanded label multiset is `w`. The first coordinate of an interval is its
length minus one. The number of intervals is at most the cardinality of
`w`, and every first coordinate is strictly smaller than that cardinality.
Every label occurs in `w`. Thus the lists come from lists of bounded length
over a finite set even when the ambient label type is infinite.

`intervalPositions c p` consists of the positions in `p` carrying `c`.
`markInterval` records a position by splitting the list into the part before
it, the interval itself and the part after it. `intervalMarks c w` consists
of all such marked lists for `p` in `intervalLists w`.
`sum_intervalMarks` rewrites a sum over them as a double sum without losing
multiplicities when intervals coincide.

`sum_insert_join_intervalLists` holds for any function on marked lists with
values in an additive commutative monoid. For each `p` in `intervalLists w`,
add the values on all insertions of the marked singleton with label `c`
and on all lengthenings of an interval marked at a position carrying `c`.
This gives the sum over `intervalLists (c ::ₘ w)` with a position carrying
`c` marked. Indeed the two maps are injective. A marked singleton in the
result recovers its insertion gap by deleting it. A longer marked interval
recovers its source by shortening it, retaining its label and position.
The two cases partition the new marks. These identities concern the finite
indices and do not assert identities of the individual contour integrals.
