# Weighted finite sums over fibres

`weightedFibreFinsum` concerns a map \(\pi:T\to S\), a complex weight
\(w(a)\) for each \(a\in S\), and nonnegative real entries \(b(t)\) with
finite support on each fibre. If the weighted fibre totals have finite
support in \(S\), the individual entries \(w(\pi(t))b(t)\) have finite
support in \(T\). The sum of the individual entries equals the sum of
the weighted fibre totals.

A nonzero weighted entry has a nonzero weight and a strictly positive
real entry. Mathlib's `finsum_pos` makes the corresponding fibre sum
strictly positive. Thus the image of the individual support lies in the
finite support of the weighted totals, and its intersection with each
fibre lies in the image of the finite support of \(b\) on that fibre.
`Set.Finite.of_finite_fibers` then gives finite support in \(T\).
The proof rewrites both finite sums using their support finsets,
partitions the individual support with `Finset.sum_fiberwise_of_maps_to`,
and moves complexification and the constant weight through each finite
fibre sum.

This elementary reindexing is derived from the indicated Mathlib lemmas.
It applies to the grouping by conjugacy data in the point-count
comparison of Kottwitz, *J. Amer. Math. Soc.* **5** (1992), equations
(19.2)–(19.5), when the fibre entries are integrals of a characteristic
test function and the remaining factors are fixed on each fibre.
