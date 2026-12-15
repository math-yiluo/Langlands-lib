# Tame models in restricted product coordinates

`HasKPTameModel` records that the lifted level at a place is compact open
and that an automorphic summand has an irreducible admissible isotypic model
there whose level-fixed space has dimension at most one. The zero-dimensional
case is included because the family of summands can be chosen before testing
for fixed vectors.

`KPTraceCoverData.tameModel` proves this property at each tame finite place
for every genuine discrete summand with the specified coefficient character
and finite invariant measure. It starts from `exists_tameTraceModel` in the
twisted local coordinates. The homeomorphism `traceLocalHomeomorph`
identifies the local actions by `traceLocalEquiv_embedding` and the levels
by `traceLocalEquiv_level`. The transport lemma `HasKPTameModel.of_equiv`
pulls back the model along this homeomorphism, preserving admissibility,
irreducibility and isotypy. The level is the homeomorphic image of the
compact open subgroup. The fixed vector subspaces agree after pullback,
and the dimension bound follows by separating the zero subspace from the
nonzero case of the fixed line theorem.

`HasKPTameModel.replacement` applies to any left level-invariant factor and
any Hecke corner element at that level, under the local topology and Haar
measure assumptions in the theorem. Their convolution gives an
`IsKPSphericalReplacement` with multiplier equal to the isotypic character
on the corner test. By `kpIsotypicCharacter_eq` the chosen model computes
this multiplier independently of its realization.
