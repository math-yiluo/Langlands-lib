# Integral variables for the restricted group

`SimilitudeIntegralDatum.ExtensionOrder` records the order cut out by an
extension basis and its two tests for compact powers. For the scalar algebra
it uses all the coordinates of the basis. For the extended centre it uses
the projections to the completed CM centre, tested at every place above
the given one. `eventually_extensionOrder` combines the cofinite order
construction with the two tests proved in `SimilitudeIntegralSlices`.
The disjointness hypothesis of the global datum supplies the field
condition for the tensor product of number fields.

For an integral chart and such an order, `upper_level` identifies the
pullback of `similitudeRestrictedIntegralVariables` with the upper
hyperspecial subgroup. The model over the local completion may use any
realization charts compatible with the datum, and the group comparison
uses the given integral adjoint chart.

The proof first commutes the coordinate projections through scalar
extension of the chart, by additivity and the formula on pure tensors.
It applies lower integrality to each projection and uses the order test
on the extended centre. Naturality of affine points under exchange of
the tensor factors identifies the coordinates for restriction of scalars
with the upper algebra comparison. The continuous coefficient isomorphism
then transports the compact powers test for matrix entries. Finally
`IntegralBasis.values_iff_level` treats both the matrix and its inverse,
using continuity of the scalar comparison to control the two multiplier
variables as well.
