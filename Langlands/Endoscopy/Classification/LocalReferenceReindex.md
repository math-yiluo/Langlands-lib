# Reusing measured orbital data at equal ordered embeddings

This internal lemma concerns the ordered tests of AGIKMS §1.6, pp. 21–22
and their use in the character comparison of §5.4, pp. 102–103. Two keys
of the same atlas may use the same embedding, with the same ordered group
orbits, even when the packet keys differ. `MeasuredRows.reindex` transports
the measured data in this situation. The embedding index includes the
ambient group and the two target groups in their given order.

The proof separates the three groups of the embedding from the groups
at the two factor keys. In these coordinates the product map is the
ordered entry's product map followed by the two casts along the group
equalities. These casts agree by definition with `Side.atPoint`.
The measured classes use the original adjustment by `orderedUnit`
at the indexed groups. Eliminating the index equality and both pairs
of group equalities puts the orbit data in one type. The heterogeneous
equality of the ordered orbits is then an ordinary equality, and the
entire measured witness transports, including its mixed evaluations.

`reindex_data` records that the entry, measured classes and scale function
are preserved under transport. Equality of group orbits is an explicit
hypothesis. The lemma requires no equality of the parabolic cuts or
of the parameters and makes no assertion about the Levi witnesses.
