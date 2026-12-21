# The ordinary complement of the removed segments

`jacquetOrdinary` proves [JacquetOrdinaryStatement](JacquetOrdinary.md). The two assertions use the same ordinary pieces `piece c j` from the larger standard module.

## Retained segments

For each segment $j$ in the smaller multisegment `Q.m₀`, inclusion lets us apply both segment formulas. Fix a Weil element $w$ and a Deligne element $z$. Surjectivity of `finProdFinEquiv` writes the row and column as pairs of Weil and Deligne indices. The norm power and Deligne entry agree because both formulas use the same segment. Equality of the Weil representations on the retained labels gives equality of the remaining matrix entries. Extensionality now gives `Q.segment j = c.mark.ordinary.segment j` in the chosen coordinates.

`Multiset.map_congr` replaces the smaller pieces by the larger ones on precisely this multisegment. Thus `Q.decomposes` gives the realization in `Retained`, with `Q.φ` as the tempered piece and the assumed simultaneous conjugacy for its comparison with the original tempered part.

## Complement and labels

Write $R$ for `removed δ d k s`. Under `DirectSumLStatement`, `exists_realizes` constructs an ordinary parameter $Q$ from the pieces of $R$ paired with their conjugate duals (ordinary duals in the split case). Mapping `piece c` over the assumed multisegment equality preserves the sum and every multiplicity. `Realizes.isBlockSum` combines this equality, the tempered comparison from `Retained` and the three realizations to express the original ordinary parameter as $\varphi\oplus Q$ up to simultaneous conjugacy.

For this same $Q$, `SegmentBlocks` supplies both block comparisons for each removed segment. The forward implication of `realizes_paired_iff_initialFamilyShape` gives its presentation by the positive and reflected labels. `JacquetSegments.labels` identifies their multiset with `pairs b d k s`. There are $k-1$ pairs of length one with doubled twists $\pm(d-1)$ and one pair of length $s+1$ with doubled twists $\pm(d-1+s)$, all at Weil label $b$. When $s=0$ this counts all $k$ identical pairs.
