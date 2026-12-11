# Coordinates of noncompact imaginary coroots in the complex Levi Cartan centralizer

The normalized coroot vector of `NoncompactCartanCorootCocharacter` lies in the complex Cartan directions of the full Levi. Its exponential belongs to the Cartan centralizer by `mem_complexLeviCartanDirections_iff`. The resulting homomorphism `noncompactCorootInComplexLeviCartan` takes the complex unit group to that centralizer.

Left multiplication by the coroot vector is diagonal in the joint Cartan eigenbasis. The coroot period \(2\pi i\) forces each diagonal eigenvalue to be an integer. The exponential formula for the coroot therefore expresses each of its diagonal entries as an integral power of the argument. Substitution into the inverse monomials from `ParabolicLeviCartanDiagonalImage` gives a cocharacter vector in the coordinates of the centralizer.

The theorem `exists_complexLeviCartanCorootCoordinates` uses the same coordinates for the coroot vector and for the conjugation matrix of `ParabolicLeviCartanConjugation`.
