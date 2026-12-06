# Cohomology of multiplier-one constituents

For a Harris representation with central character, unitary on the norm-one slice, `RealRepresentation.exists_normOneUnitarySubspace_irreducible_cohomology` selects a closed irreducible subspace for the multiplier-one restriction with nonzero cohomology in the specified degree. The selected subspace uses the compact and Lie actions on its finite vectors from the original Harris pair. The coefficient module is the same algebraic representation as for the original cohomology.

The multiplier-one restriction is irreducible or has two closed irreducible orthogonal summands by the index bound and the unitary index-two splitting. The irreducible case uses the full space. Projection followed by inclusion is the identity on the original finite part. The same holds after tensoring with the algebraic coefficients, so projection induces an injection on relative cohomology.

In the split case the sum of the two projections followed by their respective inclusions is the identity on the original finite part. Tensoring with the algebraic coefficients preserves this equality. Linearity and functoriality of the cohomology maps give the same equality on cohomology. If both summands had zero cohomology, the projections would send a nonzero original class to zero and the sum of the two composites would kill it.
