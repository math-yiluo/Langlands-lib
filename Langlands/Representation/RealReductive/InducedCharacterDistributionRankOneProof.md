# The induced character distribution in split rank at most one

`inducedCharacterDistributionRankOne` proves
`InducedCharacterDistributionRankOneStatement` for a real reductive group with
connected real points. The proof compares the central split Lie algebra with
the parabolic split Lie algebra, which always contains it.

If the inclusion is strict, the rank hypothesis makes the zero Levi compact.
The irreducible unitary inducing representation then has finite-dimensional
Hilbert space. Choosing auxiliary Haar measures on the Levi slice and
nilradical gives the result by
`ParabolicPair.inducedCharacterDistribution_of_finiteDimensional`.

If the split Lie algebras are equal, the Levi subgroup is the full group.
`ParabolicPair.inducedCharacterDistribution_of_fullLevi` gives the trace and
integrability directly from the inducing character.
