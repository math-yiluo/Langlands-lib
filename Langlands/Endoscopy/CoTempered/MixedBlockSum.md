# Addition of multisegments for direct sums of parameters

For the ordinary labels of the mixed GL rows in AGIKMS, Corollary 4.5.3 and §7.6, `BlockLabel.sum` proves that an equality of Weil–Deligne classes expressing a finite direct sum gives addition of the corresponding multisegments, with multiplicities. The only input from the correspondence here is a common supercuspidal map.

Take the chosen uncentered block decompositions of the summands. Index the combined list by pairs consisting of a summand and a block in its decomposition, then reindex by a finite ordinal. `sigmaEquiv` identifies the direct sum on these pairs with the iterated sum. Both the Weil action and monodromy commute with this identification coordinate by coordinate. The multiset of the combined list is the sum of the individual multisets by the finite sum formula over dependent pairs.

`artinSum` applies the result to `artinWD`. Given an equivalence from the sum of the geometric pairs to the geometric pair of the target, dualize it and use the equivalence between the dual of the sum and the sum of duals. This accounts for the change of convention before applying `sum`.
