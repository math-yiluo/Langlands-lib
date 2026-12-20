# Good-parity blocks in packet coordinates

`StarGoodBlocksStatement` connects the good-parity reduction of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, to the block notation of Lemma 7.2.3, p. 125. It concerns the same inducing and ambient occurrences as the input `StarKeyData`.

`StarGoodBlocks` assumes there are no bad pairs, the Deligne length of the distinguished GL factor is one, and the inducing parameter becomes tempered on interchange of the two special linear factors. It gives a tensor presentation of each inducing block with trivial Deligne action, the comparison of traces in the packet coordinates, conjugate self-duality of the Weil factor, and the type comparison when its class agrees with that of the distinguished GL factor. `BlockTraceCatalog` identifies the catalog labels by their characters.

For a naming of all irreducible Weil classes by a type \(W\), the multiset contains one pair of Weil label and Arthur length per good occurrence. The dimension assigned to a label is its Weil rank. The conclusion realizes this multiset in `StarCaseData` with the original scalar data, the expected total degree, a distinguished GL label, and a single function of label and length giving the component value at every occurrence. The function is unconstrained away from occurring pairs.
