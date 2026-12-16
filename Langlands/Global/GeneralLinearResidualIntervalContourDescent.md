# Descending through the distinguished singleton labels

This is the algebraic induction in Mœglin–Waldspurger (1989), §III.6,
pp. 659 and 662–664, for entries in a complex module. The entries may, for
example, be functions of two translations. The argument separates the
factorial averaging from all other constants.

After the first \(t\) distinguished singletons, `intervalTailLabels L t`
is the multiset of the remaining labels. A list `p` expanding to this multiset
has \(s\) tail intervals and hence \(r=t+s\) intervals in all.
`intervalAverage` weights the entry of `p` by \(1/s!\).
`intervalAverage_weight` recovers `intervalContourWeight` when the entry
already contains the scalar \(a/(2\pi)^{r-1}\).

For the next singleton with label `c`, `IsIntervalMove` requires that every
marked insertion give the same stationary entry and that the original entry
be this stationary entry plus the marked lengthenings at positions carrying
`c`. This relation is additive under finite sums. `of_ratio` absorbs the
ratio of the new and old scalars into the entries when the original scalar
is nonzero and the scalars agree on all insertions.

`HasIntervalStep` also requires that the marked contributions for each new
list sum to its entry. The module assumes these local identities. It does
not prove them for a particular intertwining family.

In `IsIntervalMove.average` the \(s+1\) insertion positions each receive
weight \(1/(s+1)!\), recovering the total stationary weight \(1/s!\).
Lengthening leaves the number of tail intervals unchanged. The finite
bijection `sum_insert_join_intervalLists` now proves equality of the two
averages. `intervalAverage_descent` iterates these equalities. With all
labels distinguished the tail multiset is empty and its only list is the
empty list. The initial entry therefore equals the final average over
ordered lists with the full label multiset.
