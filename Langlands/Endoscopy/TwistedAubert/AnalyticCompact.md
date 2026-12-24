# Analytic variation on the compact picture

For the deformation of induced representations in the comparison of
AGIKMS §4.3, pp. 84–86, one can work in the fixed space of sections at
parameter zero. `CompactVariation.of_polynomial` restricts a polynomial
operator on the unramified characters to an analytic curve of parameters
through a neighborhood of zero. The polynomial expansion for each vector
is a finite sum of fixed vectors multiplied by regular scalar functions.
Their evaluations are analytic, giving an `AnalyticOperator` on the curve.

For a rational intertwining family, this applies to its fixed numerator.
The denominator is analytic by regularity of the scalar function.
`CompactVariation.translate` restricts to the maximal compact subgroup,
uses compact chart translation, then retracts to the fixed induced space.
Polynomiality of the chart translation gives analyticity on vectors.

The formula `translate_apply` identifies this operator with group action at
the varying parameter transported by `extendParameterEquiv`. At zero this is
the original action. Using the same transport for the numerator, the
intertwining property of the actual numerator gives `numerator_translate`
at every parameter, including zeros of the denominator.
