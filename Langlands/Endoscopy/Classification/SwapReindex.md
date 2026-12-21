# Full component groups under interchange of the two special linear factors

For the component comparison used in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Theorem 5.4.1, pp. 102–103, consider a co-tempered key and its tempered source. Use the presentation by good occurrences, with the full component quotient as in §§1.5–1.6 and Lemma 4.4.4(2). The hypotheses here give an equivalence of good occurrences preserving and reflecting isomorphism, together with the tempered source and the equality of swapped parameter classes. The construction of the equivalence from the block labels is separate.

`GoodFamily.reindexFull` sends the occurrence generator at $j$ to that at $a(j)$. The map `BlockInclusion.of_full` descends through the relations identifying isomorphic copies and killing the all-ones vector. Its inclusion is injective. Surjectivity follows on representatives by projecting along the index embedding and padding back, which restores every coordinate since $a$ is onto. The map is linear over $\mathbf F_2$.

`PacketTable.Swap.ofReindex` uses the resulting additive equivalence as the full quotient comparison. `blocksOfReindex` uses the same occurrence map and the supplied dimension equality to give `Swap.Blocks`. In particular it preserves the chosen correspondence between repeated occurrences.

For any `Swap.Blocks`, `det` transports the determinant functional on the coordinate modules. `quotient_mkQ` expands a general vector into coordinate generators and uses that each coefficient is zero or one. `pairing_mkQ` evaluates the pulled-back old packet character on that vector by evaluating the original packet character on its reindexing. This includes the Arthur sign element with the parity taken on the co-tempered side.
