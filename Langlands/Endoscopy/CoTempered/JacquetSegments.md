# Segments removed in a Jacquet step

The formulas come from §§7.4–7.5 and Theorem C.5.1 with Corollary C.5.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 129–132 and 177–178.

Write $x=(d-1)/2$. The positive segment `seg ρ d j` runs from $x$ through $x+j$, with twice-midpoint $d-1+j$ and length $j+1$. Suppose the initial derivative order is $k>0$, the next $s$ orders are one, and the string then stops. `removed` consists of $k-1$ copies of the point at $x$ together with one segment ending at $x+s$. The lemma `segments` deduces the multiset identity from `NegativeStringResult.one_after_first`. When $s=0$ the segment is a point as well, giving exactly $k$ copies.

Adding the same doubled multisegment of Definition 6.4.1 to both standard data preserves the difference by commutativity. Passing to opposite segments maps this difference term by term. These identities on multisegments do not assert embeddings.

The two labels `label` and `reflected` use a common Weil class $b$ and opposite twice-midpoints. `labels` computes the multiset of pairs by distributing the maps and regrouping the repeated singletons. Identification of these labels with actual ordinary blocks requires the corresponding conjugacies. For (a), $k=m$ and $s=(t-d)/2$, so `pairsA` recovers `JacquetGamma.extendA C 0`. For (b), $k=m-1$ and $s=0$, so `pairs_zero` gives $m-1$ pairs of length one. All products of multiplicities in these descriptions are multiset sums, so coincident labels keep every copy.
