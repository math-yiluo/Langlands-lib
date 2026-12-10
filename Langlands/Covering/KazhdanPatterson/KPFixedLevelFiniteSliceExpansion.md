# Finite-slice expansion at a fixed character and level

`exists_kpFixedLevelFiniteSliceExpansion` gives finitely many purely finite translates at
positive rank for the sections of one inducing character fixed by a given level subgroup.
For a purely finite argument, the coefficients expressing its right slice in those
translates are independent of the section being expanded and of the archimedean
argument. Each coefficient is a fixed linear combination of evaluations of finitely
many test sections at the given finite argument preceded by fixed archimedean points.
The map `kpFixedLevelFiniteSliceCoefficients` records these linear combinations.

The proof applies `kpFiniteSliceRepresentatives` to the functions on pairs consisting
of an archimedean point and a fixed-level section. The finite representative family
spans every purely finite right slice on this product. A basis extracted from the
family has an invertible evaluation matrix, whose rows select the test points and test
sections. Multiplication by its inverse recovers the coefficients, and evaluating the
result at an arbitrary pair gives the expansion.
