# Small conjugation slices for regular matrix products

The regular commutant of a point in the product of general linear groups
meets every nearby conjugacy class. The conjugator can be taken in any
prescribed identity neighbourhood and the point of the commutant can be taken
in any prescribed neighbourhood of the original point.

In each component, the directions given by commutators and by powers of the
regular matrix span its full matrix algebra. This makes the differential of
the conjugation map with the commutant as slice surjective. The local
submersion theorem gives the assertion in a component, and the topology of
the finite product gives it for the matrix product.

A conjugate of the original regular matrix that belongs to its commutant
satisfies the original characteristic polynomial in a finite reduced
commutative algebra. The root set is finite and its values other than the
original matrix can be excluded by an open neighbourhood. Consequently a
sufficiently small conjugator that sends the original matrix into its
commutant commutes with the original matrix.

The two arguments combine the matrix decomposition in `RegularMatrixSlice`,
the differential in `LieConjugationSliceSubmersion` and the regular commutant
description in `RegularNormCentralizerAlgebra`.
