# Howe finiteness under an open finite-index subgroup of units

`Langlands.HarmonicAnalysis.localAlgebraSubgroupCharacteristicConicFiniteness.{u, v}` proves
`LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, v}`. The field and algebra
universes are independent. In the normed field structure `LocalGalois.localNormedField F`,
the finite-dimensional algebra has its module topology and a proper metric.
`UnitConjugation.semisimpleIdempotentOrder` supplies a compact open order with an idempotent
generator of each left ideal.

The order criterion `UnitConjugation.subgroupCharacteristicConicFinitenessFromOrder` selects
a contracting scalar using the openness and finite index of `Γ`. With that scalar the
grading and congruence conjugators belong to `Γ`. In the compact order sphere, finitely many
neighborhoods of nilpotents admit decreasing coset averages. Characteristic size puts the
intersection of a sufficiently small characteristic cone with the sphere inside their union.
Rescaling transports these averages to the order levels containing the given compact open
additive subgroups, with the same cone parameter. For each norm bound, evaluation on the
finitely many cosets meeting a compact order level separates the resulting lattice
restrictions, by induction on the least order level containing a coset center. The criterion
uses only openness and finite index, so it applies to the commutator-containing subgroups
in the statement.

The decreasing-average and compactness argument is the order-filtration form of Howe's
finiteness in Harish-Chandra's *Admissible invariant distributions on reductive p-adic groups*
(1999), Theorem 11.1, Lemma 11.9 and §13. [Harish-Chandra 1999](https://doi.org/10.1090/ulect/016)
