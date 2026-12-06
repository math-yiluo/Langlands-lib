# The discriminant fiber measure on the rank-one quotient

For a closed orbit in the rank-one coordinates, inverse conjugation embeds
the left quotient by the unitary stabilizer into \(\mathbb R\times\mathbb C\).
Pull back the fiber measure of the base point's discriminant level along this
embedding. The resulting measure is regular, right-translation invariant,
and nonzero exactly when the orbit has nonzero mass in the fiber measure.
Pushing the pullback forward along the embedding recovers the restriction
of the fiber measure to the orbit.

The embedding takes compact sets to compact sets, and the fiber measure is
finite on compact sets. The quotient is homeomorphic to a closed subspace of
\(\mathbb R\times\mathbb C\), so local finiteness gives regularity. Right
translation by \(g\) corresponds to conjugation by \(g^{-1}\), which preserves
the fiber measure by `harrisShelstadRankOneAdjointMeasure`. Evaluating on the
whole quotient gives the nonzero mass criterion.

Suppose the stabilizer carries a regular right-invariant Haar measure and the
orbit has nonzero fiber mass. With the Borel measurable structures on the
group, stabilizer and quotient, Haar uniqueness on the actual left quotient
then identifies any nonzero regular right-invariant quotient measure with a
positive scalar multiple of the pulled-back measure.
