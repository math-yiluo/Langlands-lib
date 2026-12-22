# Restricting a Cartan along a nested parabolic pair

Let \(Q\) have split part \(\mathfrak a_Q\) contained in the split part
of a theta-stable Cartan \(\mathfrak h\). The Lie algebra of the identity
component of the zero Levi has a natural inclusion into the original Lie
algebra. `partialLeviCartan` is the inverse image of \(\mathfrak h\)
under that inclusion. This construction extends the intersection argument
of `isCartanSubalgebra_zeroLevi_compactPart` to smaller split subspaces.

The proof of `isThetaStableCartan_partialLeviCartan` uses the projection
of `ParabolicLanglands`. Every Cartan vector commutes with the chosen
split part. Subtracting its split projection gives a vector of the zero
Levi that still belongs to the original Cartan. Consequently a normalizer
of the intersection in the Levi normalizes the whole Cartan, since its
bracket with the split part vanishes. Self-normalization follows from that
of the original Cartan, nilpotence follows from commutativity, and theta
stability follows by restricting the involution.

Suppose \(P\) has split part the entire split part of the original Cartan.
The split part of the intersection is exactly
\(\mathfrak a_P\cap\ker(\operatorname{splitProj}_Q)\), the split part of
the parabolic used for induction in stages in the connected zero Levi.
This follows from `mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero` and the
unchanged dagger. The dimension therefore drops by
\(\dim\mathfrak a_Q\) by `finrank_zeroLeviParabolic_splitPart`.

Every compact Cartan vector lifts to the intersection by the compact
part lemma for \(P\) and the inclusion of split parts. Finally, the
commutator of two Levi vectors belongs to the zero Levi because it
centralizes the split part and the commutator identity for the trace
form makes it orthogonal to that part. This provides a membership test
for the vectors of real root triples.
