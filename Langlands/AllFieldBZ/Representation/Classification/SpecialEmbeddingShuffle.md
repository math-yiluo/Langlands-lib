# A shuffle from a common irreducible subrepresentation

For a product datum \(d\), `Pos d` consists of a segment position and an index in its descending word. `Shuffle d e` gives a bijection of these positions preserving the actual cuspidal datum. Within each source segment the target **segment index** is monotone. This weaker ordering of positions suffices for comparing segment means.

Suppose \(\pi\) embeds into two products of heads \(d,e\) of positive rank. `headSupport` and `glSupercuspidalSupportUniqueness` show that their cuspidal contents agree. Taking cardinalities gives equal word lengths.

Compose the second injection with `wordEmbedding` for \(e\). For the flattened shape \(C\) of that word, `exists_ne_zero_normalizedJacquet_hom` gives a nonzero map from the Jacquet representation of \(\pi\) to the word tensor. Irreducibility of the tensor makes this a surjection. Exactness gives an injection of the same Jacquet representation into the Jacquet representation of \(d\), as in `SegmentFullJacquetAssembly`. Thus the tensor is a smooth subquotient, and `glCuspidalTensor` supplies quasicuspidality.

`identify` and `classes` now give equality of entries under a particular block bijection. Compose it with the flattening and unflattening equivalences to obtain the desired bijection of occurrences. To prove `blockMono`, take the first coordinate in each source member block. Minimality makes their images strictly increasing within a source segment. Target block indices are monotone in the coordinate, and the outer index after unflattening is monotone by `flattenBlockEquiv_lt_iff`. This proves `shuffle`.
