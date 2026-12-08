# Weak cuspidal supports of irreducible subrepresentations of products

`KPCuspidalSegment.weakSupportMultiset` records every weak class of a
segment member with its multiplicity. For the segment socle, the
inducing word itself supplies this weak cuspidal support. For the
Hilbert-pairing Steinberg family, the cosocle has a weak cuspidal
support from its realization as a socle of the reversed segment.
The full cosocle support formula uses `KPTensorFactorsFor` to
identify that support with `weakSupportMultiset`.

In positive total rank, assume `KPProductCalculus` for the cover
family and supply weak cuspidal supports \(S_i\) of the irreducible
inducing factors. Any supplied weak cuspidal support \(T\) of an
irreducible subrepresentation of the product equals the multiset
sum of the \(S_i\). The factor witnesses give embeddings into
inductions from quasicuspidal data. Induction in stages and
`isKPWeakCuspidalSupport_eq_flatten_anySizes` identify \(T\) with the
classes indexed by the refined blocks. Reindexing gives the sum over
the original factors. For an ordered multisegment product from a
coherent choice with the segment support witnesses, those summands
are the segment multisets.

The support here is the weak cuspidal support of Kaplan, Lapid, and Zou,
§5.4. The segment calculations use the constituent formulas of
Proposition 7.2.
