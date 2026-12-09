# Range comparisons with spectator blocks

`DiscreteSeriesSpectatorShuffleStatement` concerns two regular normalized
intertwiners over \(\mathbb R\) or \(\mathbb C\). Their permutations act
within the blocks of a common coarse Levi, and their source refinements
use irreducible admissible discrete series. Suppose the two coarse
parameters agree, their flattened targets define the same submodule of
scalar functions on the ambient group, and the two regular inner values
have equal ranges on each coarse block. Then the two ambient function
ranges agree.

The proof applies `discreteSeriesInternalNormalizedRange` to each
permutation. Equality of the inner function ranges identifies the inner
submodules and hence the tensor spans that constrain the compact slices.
The common target submodule and the common slice conditions give
equality of the ambient ranges.

`normalizedValue_range_eq_of_reversalShuffle` supplies the inner range
comparison for a regular square. The normalized cocycle identifies the
regular value for the product permutation with the reversal followed by
the shuffle. `discreteSeriesReversalShuffleImage` identifies its range
with that of the last arrow of the comparison path when the preceding
arrow is onto or when the comparison range has an irreducible induced
realization. On a spectator block, equal identity ranges supply the
inner comparison directly.

These are derived range comparisons for the induction-in-stages step
used by Mœglin and Waldspurger in *Le spectre résiduel de GL(n)*,
Annales scientifiques de l’École Normale Supérieure 22 (1989),
Lemma I.8(ii), printed pp. 637–638. In the irreducible case, an embedding
realizing the local comparison range and irreducibility of its source
are hypotheses.
