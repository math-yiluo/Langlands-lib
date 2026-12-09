# Constituent span for paired Levi and refined Jacquet traces

Over a characteristic-zero nonarchimedean local field, fix a block Levi,
a refinement, a circle-valued determinant character and Haar measures on
the outer Levi and the product of the inner Levis. For each admissible
outer Levi representation with a determinant-covariant endomorphism, take
the pair of its twisted distribution and the twisted distribution of its
normalized refined Jacquet module in product coordinates. Admissibility
of the second action follows from
`Parabolic.isAdmissible_normalizedRefinedJacquet` and transport along
`refinedLeviEquivContinuous`.

`kappaRefinedJacquetPairedSpan` takes an admissible finite-length outer
Levi representation. Its trace pair lies in any complex subspace
containing the corresponding pairs for all its irreducible subquotients
and their determinant-covariant endomorphisms. Both distributions use
the same endomorphism before and after descent.

The proof uses `characterTwistedEnd_socle_induction`. For a semisimple
representation the inclusion and projection resolution of the identity
descends on Jacquet quotient representatives. The covariant diagonal
endomorphisms descend by the same formula, so the two distributions are
the sums of the corresponding diagonal traces. In a short exact
sequence, `twistedDistribution_shortExact` gives additivity for the
outer distribution and `kappaRefinedJacquetTraceExactness` gives it for
the refined distribution. The zero representation has zero traces.
