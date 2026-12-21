# Simultaneous unramified comparison of the local families

For a local datum $L$ and regular parameter $b$, `LocalData.diagramPeriod`
is the product of the ordinary scalar period at the image of $b$ and
the scalar periods of all induced rows at their restrictions of $b$.
This is a positive integer, with the empty row product interpreted as one.

`LocalData.ScalarDiagram` collects scalar realizations for the ordinary
family and each induced family at a single upper parameter. The
construction is derived from `LocalLieFamily.scalarRealization_nonempty`.
Assume the lower families are normalized and the absolute Weyl group
order is a unit in the lower separable closure. Take a finite unramified
stage with compatible scalar tower on its separable closure and degree
congruent to one modulo both the order of the quotient group and
`diagramPeriod`. Then `scalarDiagram_nonempty` produces such a diagram
at the canonical parameter lift.

Indeed, all the individual congruences follow from divisibility by the
factors of the product. `RootInduction.weyl_dvd` makes the Weyl order
of each row a unit as well. The lift of the parameter commutes with the
ordinary image and each restriction by `parameter_image` and
`parameter_restrict`. Apply the single-family construction to these
parameters and choose the resulting realizations simultaneously.

`ScalarDiagram.data` uses the induced character theorem to equip the
upper families with a character. Its families are normalized. Given
equality of the two character values on corresponding ordinary classes,
`ScalarDiagram.toScalarLift` supplies a lift for the descent theorem
`LocalData.equation_of_scalar_lifts`. The equality of character values
is a separate hypothesis of this last construction.
