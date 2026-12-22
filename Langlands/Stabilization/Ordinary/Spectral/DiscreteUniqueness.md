# Unitary character expansions of the discrete trace

Arthur, *A stable trace formula III*, §9, pp. 131–132, compares character
expansions after extending tests by outside units and varying the set of
places. Here we prove the coefficient comparison on the full **unitary**
fibre of an ordinary discrete system $D$ on a global $K$-group. The ordinary
expansion is `discreteAt_expansion_all`, using the central character as in
*A stable trace formula I*, §3, (3.6), p. 40.

Fix a level $L$ and a radius $t$. `D.Fibre t` is the disjoint union over the
components of the norm-one unitary classes with the specified radius and
central character. `TraceableOn L c` requires the lifted operator for each
class with nonzero coefficient to be trace class on every test at every
refinement of $L$.

Assume `NormOneDetectionStatement` and `NormOneSquareStatement`.
`eq_zero_of_hasSum` says that a traceable coefficient family whose character
series sums to zero at all those tests vanishes identically. Fix a component
$i$. By `component_coverage` every norm-one test on it has the same central
projection as a lift at some refinement. Indeed one can place the test
in the $i$-th coordinate of a tuple with other coordinates zero and apply
`eventually_discreteLevel`. To restrict a relation to the same component,
`component_sum` inserts a level test into that coordinate alone. Characters
at the other coordinates vanish because integration against zero gives the
zero operator. Restricting the summation to the nonzero coefficients of the
chosen component now preserves the sum. Apply
`normOne_independentOn_of_lifts` there and vary $i$.

Assume also `M.Estimated t f` for all refinements $M$ and tests $f$ there.
`expansion_iff` proves that a family $b$ is traceable on its support and has
character series summing to `discreteAt D M t f` for every such $M,f$ if
and only if $b$ agrees pointwise with `aDisc D` on the fibre. Subtract the
ordinary expansion and apply the zero criterion. The estimates give trace
class on the ordinary support, so the difference is traceable wherever it
is nonzero. The converse uses the same ordinary expansion.

No identification of the endoscopic domain of §7 of the first paper with
unitary classes, construction of endoscopic coefficients, or proof of the
analytic assumptions is part of this comparison.
