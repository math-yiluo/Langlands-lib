# Signed partitions as the inertia of a weight space

`WeightWords P δ` consists of lists in an alphabet $P$ contained in an additive commutative group whose letters sum to $\delta$. Each partition in `Partitions P δ` can be listed this way by taking a list representing the multiset and retaining its membership proofs.

`GramOperators.partition_inertia` applies to a preconnected family satisfying `GramOperators` along a nontrivial filter, with signs in $\{1,-1\}$. Suppose the partition type is finite and the finite-dimensional subspaces under study are spanned by the words of total $\delta$ applied to the distinguished vectors. Assume the dimension equals the partition count and that the form on each subspace is nondegenerate. Then the restriction to both arguments, `restrictPairing`, has inertia parameter `signedPartitions ε P δ` everywhere.

This internal reduction uses `WordFrame.inertia`. The word representatives of distinct partitions have distinct multisets, and the product of signs is unchanged on passing to the multiset. The full spanning family inherits the required Gram limits from `GramOperators.entry`. Summing the signs of the selected representatives gives the claimed finite sum.
