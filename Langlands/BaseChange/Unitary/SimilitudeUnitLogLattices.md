# Unit logarithms and the relative norm

The product formula puts the logarithms of the absolute values of a
totally real field unit in the sum-zero hyperplane. A place enumeration
reindexes this hyperplane and its full logarithmic unit lattice.
`similitudeUnitLogBasis` extends an integer basis of that lattice to the
real hyperplane. Its basis vectors are actual unit logarithms, and every
unit logarithm has integral coordinates in the basis.

The split tensor comparison identifies each split evaluation with the
real embedding of the corresponding place. The determinant norm after
base change therefore gives the product of the embeddings over one
base place. Taking logarithms of absolute values identifies the relative
norm on integer units with addition along that fibre.

`exists_similitudeScaledUnitLogNormMatrix` allows positive powers of the
basis units. The lower exponent is \(a\), and the upper exponent is
\(ab\), so the new matrix is \(b\) times the integer norm matrix. This
follows from `fullLogUnitLattice`, `norm_tensor_pi` and the completed
place enumeration in `SimilitudeSplitRealPlaces`.
