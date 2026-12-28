# Stable restriction of the single-place span

Arthur, *A stable trace formula III*, §3, pp. 39–41, forms the global
epsilon functions by using a distinguished factor at one place and
ordinary factors elsewhere. The stable trace uses their restrictions
to the central height domain. This module compares the diagonal of
the product of regular rows with that restriction.

For a distribution basis \(B\) with regular normalization, `stableRead`
sends a class modulo the stably null subspace to its family of regular
stable orbital sums. The kernel clause of the normalization allows
each sum to descend. It also proves injectivity by lifting a class
with zero sums to a representative in the regular stable kernel.

Suppose \(V\) contains the archimedean places, the embedding is
compatible with the two central tori and every distinguished place
belongs to the splitting coordinates on every component. `asCommon`
includes the single-place span in the common tests. The measured
product convergence theorem gives membership in the full space,
and `LeviPlaceTests.bounds` gives Hecke membership after restriction.
`stableSpan` takes the stable class of this restriction. For every
stable basis element, `stableSpan_eval` identifies its descended
evaluation with evaluation on the restricted function.

Choose measured indices for the local projections of each regular
stable class \(\delta\). Suppose every combination of these projections
is admissible and the ratio of product and basis normalizations at
\(p\) is \(a_\delta\prod_i r_{\delta,i}(p_i)\), with all scalars
nonzero. `stableSpan_read` identifies the row value at the constant
tuple \((\delta)_i\) with \(a_\delta\) times the regular stable sum on
`stableSpan`. The proof expands the row on the full measured class
and applies `regularRows_stableSum`. A frame at any infinite place
suffices for this computation. Cancelling the common scalar and using
injectivity gives `stableSpan_eq_iff`. In particular, equality of
diagonal rows suffices for equality of all stable basis evaluations.
The admissibility and normalization hypotheses are used only in the
comparison with rows.
