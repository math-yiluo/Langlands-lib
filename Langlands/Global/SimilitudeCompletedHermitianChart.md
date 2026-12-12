# Completed Hermitian matrix charts

The product chart for a rational completion has a matrix factor at each
place of the centre above the rational place. The equivalence
`completedHermitianMatrixChart` rearranges the entries as a single matrix
over the product of the completed fields, then applies the inverse of
`IntegralTensor.genericFiberEquiv` to each entry.

The determinant commutes with each coefficient projection. The projections
jointly detect equality, so determinant one in the tensor coefficient algebra
is equivalent to determinant one in every factor. The kernel criteria from
`SimilitudeNormMultiplierChart` thus take the form of multiplier one and a
single determinant-one equation for both involutions.

The image of the integral coefficient algebra consists of the tuples in the
upper valuation rings. Applying this comparison entry by entry identifies the
pulled-back tensor matrix order with the pulled-back product of integral
matrix rings.
