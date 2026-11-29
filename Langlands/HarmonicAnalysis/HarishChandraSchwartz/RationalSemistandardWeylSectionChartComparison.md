# Comparison of the intrinsic and dynamic compact charts

`dynamicParameter_eq_dynamicSourceParameter` identifies the parameter
shift in the twist comparison with the source parameter determined by
the target chart. Both have the same evaluation on the literal Levi
points because the two changes of Levi presentation at the identity
are inverse on those points.

At the base representative, the source normalization has the original
split quotient and measure, with irreducibility and square integrability
as proof fields. The target normalization is conjugated from that source
normalization. `certifiedBaseComparison` reads the original certified
comparison in this presentation. `baseCompactComparison_certifiedBase`
identifies its pointwise value in the compact charts.

## The constant source chart

`sourceChart` reads the intrinsic compact picture of a twisted
representative in the dynamic compact chart of the base object at the
shifted parameter. It does not depend on the torus parameter
(`sourceChart_eq`). `sourceChartInv` composes the inverses of its four
factors at the trivial parameter, and `sourceChartInv_sourceChart` and
`sourceChart_sourceChartInv` show that these maps are mutually inverse.
`sourceChartEquiv` is the resulting linear equivalence, whose forward map
is `sourceChart` at the trivial parameter (`sourceChartEquiv_apply`).

`sourceChartEquiv_parameterFiber` evaluates this constant equivalence on
the compact picture of a literal parameter fiber. The value is the dynamic
chart of the base object at the shifted parameter, after the source fiber
identification and the identity-carrier twist transport.
`baseCompactComparison_sourceChartEquiv` combines this with
`dynamicParameter_eq_dynamicSourceParameter` and
`baseCompactComparison_certifiedBase`. The base comparison at the source
parameter determined by a target coordinate, applied in the constant source
chart, is then the target dynamic chart of the base family at the shifted
parameter.
