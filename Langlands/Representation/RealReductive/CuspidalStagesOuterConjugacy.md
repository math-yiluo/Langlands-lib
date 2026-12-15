# Conjugacy of the outer Langlands data

Suppose an irreducible Hilbert representation admits injective continuous
intertwiners into two outer inductions in cuspidal stages. For an ambient group
of inner type, `CuspidalInductionSummands.outer_conjugacy` proves compact
conjugacy of the Langlands data formed from the two opposite outer parabolics,
their restricted tempered coefficients and the outer exponents. The result
concerns the outer data only.

The proof uses the canonical Harish-Chandra module of the common source. An
injective continuous intertwiner restricts to an injective map of these modules.
Its compact intertwining map `harishChandraCompactMap` lets us pull back
admissibility from the target by bounding the compact multiplicity spaces.
Thus the irreducibility criterion for admissible representations applies to the
source, without requiring the image of the original map to be closed.

By `opposite_data` the exponent is in the positive chamber for the opposite
pair. Reversing the regular element twice recovers the original induction, so
`oppositeInductionSubmodule` identifies the embedded irreducible module as a
Langlands quotient for that positive datum. Applying this to each injection
gives the same quotient module twice. The identity equivalence and
`langlandsQuotientInjective` give the claimed conjugacy.
