# Cancellation in the matching Weyl sum

Fix an exponent $s$ and a label array $L$. `matchingIndices` keeps the Weyl
orders $\tau$ for which $(-\overline{s})\circ\tau=s$. `matchingSum` adds
these terms with the Laplace weight and the height test for the translate
$u$ in the second variable. `HasEqualitySigns` is a local condition on the
original coefficient family $g$. Near $s$, whenever $z_i=z_j$ for a pair
in `matchedEqualPairs L s` and the full labelled unit product is nonzero,
right multiplication of the source-to-target permutation by $(i\ j)$
changes the sign of the coefficient. This is a hypothesis throughout.

Suppose the ranks are equal, the profile is smooth and compactly supported,
and $G$ is a holomorphic clearing of $g$ by the full labelled unit product
on an open neighbourhood of $s$. For any entire multiplier $Q$ and fixed
$u$, `HasEqualitySigns.local_bound` bounds the stabilizer sum of $Q$ times
`matchingSum` formed with $G$ by a constant times
$\|z-s\|^{2|\mathrm{matchedEqualPairs}(L,s)|}$ near $s$.

This is a specialization of `clearedPermutationSum_eq_zero_of_swap` and
`datumOrbitSum_local_bound` to the terms selected by the reflected height
test. In source-to-target indexing the matching condition is preserved
under the transposition since $s_i=s_j$. Equal ranks preserve Weyl support.
On the equality wall, `slotWeight_swap` identifies the two weights. Hence
the sign hypothesis gives cancellation off the unit poles, and continuity
extends this to the cleared sum on the wall. Multiplication by $Q$ preserves
vanishing, so the bound follows by symmetrization.
