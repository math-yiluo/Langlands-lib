# The infinitesimal sign of a presented local parameter

The signs used in AGIKMS §4.1 (pp. 80–81) and in the proof of Theorem 5.4.1 (§5.4, pp. 102–103) are computed on the infinitesimal parameter. This module identifies the block expression `InfinitesimalData.beta` with the pair sign of the original tempered parameter. It uses a matrix comparison of the blocks and the trace decomposition in `PacketTable.Presents`. The comparison concerns the parameter side only. It does not assert an identity of twisted distributions.

## Common coordinates

`transportARep e hc` precomposes the Weil variable by the continuous inverse of a group isomorphism $e$. The two special linear variables stay unchanged. The range of the Weil action is unchanged, which preserves boundedness. Conjugacies are preserved pointwise, so `transportAClass` acts on Arthur classes. Transport commutes with interchanging the two special linear factors.

`diagonalClasses` evaluates a representative on $(w,\nu^\Delta(w),\nu^\Delta(w))$, where $\nu^\Delta$ denotes `WeilNorm.diagonal`, and takes its multiset of Weil composition factors. Conjugate representatives give the same multiset. The exchange of the two special linear factors fixes this restriction.

## Application to packets

`BlockModels.parameter` puts the Arthur class of a table key in the common coordinates of its blocks. `BlockModels.constituents` restricts the trace comparison of `Presents` to the diagonal, uses `BlockModels.trace` on each block and applies `diagonalWeil_constituents_of_trace`. This includes every occurrence in the block multiset. `constituents_original` uses `Swap.swapped` to identify the same multiset at the original tempered parameter. It needs a presentation only at the target key.

`BlockModels.diagonalSign` raises $-1$ to the pair count for the supplied duality. `OrdinaryCatalog.beta_original` takes ordinary duality and uses the identity Weil coordinates of the nonunitary rows. `quadratic_constituents` specializes to the Artin norm on the quadratic Weil subgroup. Here the inverse coordinate map must be continuous. Each chosen representative of a block has the prescribed Arthur class, so its constituents are precisely `WeilCatalog.classes`. `quadratic_beta_original` uses conjugate duality on this same multiset. In both cases the comparison applies at the original parameter without choosing a separate decomposition there.
