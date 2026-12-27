# Reduced inversion fields in a fixed source frame

This calculation connects the reduced inversion fields in AGIKMS v3
§1.7 and the additive decomposition of §2.3 to the dual weights of the
common-Levi picture of Appendix A.6. The field list used in `GammaPath`
depends on folded labels. Two different labels can have the same field.

For a chamber \(R\), `WeylWeights.crossed` takes the positive absolute
coroots whose restrictions belong to the source nilradical weights and
are missing from the weights of \(R\). It then takes the finite image
under the source fold. This counts a folded label only once. `fieldsOf`
maps the list of labels to fields using the source splitting and the
rank-one shape. This second map retains multiplicities.

`ClassicalFold.inversion_iff` assumes standard source and target Levis
and a relative signed map. If a positive coroot stays positive, the
disjointness of opposite labels and of opposite nonzero weights excludes
both kinds of inversion. If it goes negative, its restriction cannot
vanish, since a relative map preserves the positive Levi system.
Transport of the restriction and equivariance of folding then give both
inversions. This argument includes folded labels with multiple preimages.

The starting set is empty. At the target pullback `crossed_end` applies
the identification of the nilradical difference with the inverted
weights. The preceding equivalence proves equality with the inverted
folded labels, and `fields_end` gives the field list of the original
Arthur line.

`edgeFields Q R` uses the labels newly crossed from \(Q\) to \(R\).
For a step of distance one increasing the source distance by one,
`WeightPartition.between` shows that a weight lost at \(Q\) cannot
reappear at \(R\). Hence the sets of crossed labels are nested.
`fields_step` partitions the larger set into the earlier set and the
difference, proves a permutation before applying the field map and
transports it through that map. An application still has to verify the
local coefficient comparison with these prescribed fields.
