# Generation of the order in a p-adic chart

`chartOrder` is the pullback of the product of integral matrix rings under `padicMatrixChart`. It is finite over the p-adic integers by `integralMatrixOrder_fg`. Central elements have identical coordinates for all choices of place charts. Indeed, commuting with the common matrix units forces each coordinate to be scalar, and each change of chart is linear over the corresponding completion.

For an unramified CM extension and an unramified chart, `chartOrder_le_of_unitary` recovers the order from its integral unitary group and the central elements in the order. The order acting on itself on the right is its own ring of right multipliers. Thus `padicSeparator` applied to this lattice gives a central separator and `CentralSeparator.traceOne` supplies a trace-one scalar. The antidiagonal involution formula for the chart gives the required action on matrix units. The conclusion follows from `ContainsUnitary.matrix_le`.
