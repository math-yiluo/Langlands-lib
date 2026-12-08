# Equal-rank geometric measure normalization

`exists_equalRankGeometricNormalized` constructs a datum satisfying the
geometric conditions in Shahidi (1984), pp. 75–77, with any supplied rectangular
intertwining measure and any supplied common rectangular Jacquet measure.
The datum depends on the field, character, rank, and supplied scalar measures.

The determinant-weighted restriction of the prescribed matrix measure fixes
the scale of Haar measure on the general linear group and hence on its compact
integral subgroup. The compact block test at level one gives a positive finite
ratio to the product of the additive masses of the maximal ideal. Scaling two
coordinates by this ratio and its inverse fits the compact equation and
preserves the Fourier row measure. The scalar center measure is obtained by
pulling back the first coordinate and weighting by the inverse absolute value.
Its scale and the reciprocal scale in the unipotent column preserve the central
compact equation and Iwasawa formula. The first-column constraints and the matrix
measure are supplied by `exists_equalRankCoordinateFactors`.

Weil compatibility for the smaller group supplies the unprimed quotient
measure. The primed measure is its reflection. The product identity for
unipotent Haar measure and the radical coordinate pushforwards give the
remaining geometric equations. The identical Jacquet measures and the
intertwining measure are those specified at the start of the construction.

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures
for GL(n)*, Amer. J. Math. 106 (1984), 67–111.
