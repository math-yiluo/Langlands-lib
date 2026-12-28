# The Weyl quotient and both normalized actions from a single Jacquet cell

This construction concerns the rank-one inputs to the reduction of AGIKMS v3, Theorem 1.8.1, §§2.1–2.3 and §2.7. It applies when a single Jacquet cell for the scalar functional of §1.8, p. 27, covers both unipotent radicals. The quotient measure of the Weyl operator of §1.7, pp. 24–25, is assumed to be the pushforward of this cell measure.

`JacquetCell.Full` records these two subgroup equalities, the inverse relation between the long representative and the chosen Weyl representative, and the measure equality. `Full.chart` composes the measured root parametrization with projection to the quotient. The projection is measurable by continuity. `Full.target_mem` verifies target Levi membership by applying conjugation to the source diagonal.

`SplitCell.coordinates` uses the inverse of the split long element in the Weyl integral. `UnitaryCell.coordinates` uses the involutive unitary representative and the product measure on the extension field and the trace-zero line. In each case the full domain gives the two half-moduli and unimodularity by `FullRadical`. A single eigenvalue for the functional on the source Levi now gives both normalized transformation laws by `RootTorus`. In the unitary case the norm-one character is unchanged.

The resulting charts have the original group homomorphism. The construction leaves the choice of root data, the source diagonal and its action, the measure equality and the analytic continuation of the Jacquet functionals to the application.
