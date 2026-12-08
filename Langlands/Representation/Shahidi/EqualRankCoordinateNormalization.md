# The equal-rank row and matrix factors

Items 3 and 5 of Shahidi (1984), pp. 76–77, identify the first column of the
matrix measure with the factors of the self-dual row measure. In rank \(r+2\),
`exists_equalRankCoordinateFactors` scales the first two factors of the row
by \(c^{-1}\) and \(c\). The whole row measure is unchanged and the product
of the last \(r+1\) row factors scales by \(c\). Assigning these measures
to the first column and scaling one further entry in the second column by \(d\)
makes the matrix measure \(d\) times the original rectangular measure.

`matrixCoordinateMeasure_scale` verifies the product of entry scalars on
measurable boxes using `rowCoordinateMeasure_scale` and product measure
uniqueness. This calculation provides the factors used in the compact volume
and first-column equations.

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures
for GL(n)*, Amer. J. Math. 106 (1984), 67–111.
