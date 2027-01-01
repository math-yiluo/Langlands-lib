# Opposite standard weights of tempered classical Levi parameters

The `oppositeBlocks` lemmas extract `TemperedOppositeBlocks` from the
classical tempered Levi parameter predicates. This is an internal consequence
of the block assignments in those predicates. It allows `reflected` or
`unitaryReflected` to be used with the corresponding identification of the
Weil–Deligne pairs on restricted coroots.

For split symplectic and odd special orthogonal groups, a nonzero restriction
of a coordinate implies that its evaluation on the split centre is nonzero.
`GLBlocks.inside_of_nonzero` locates its cut interval. The tempered general
linear parameter there determines both signs by `TemperedOppositeBlocks.ordinary`.
At zero the base Weil group equivalence exhibits every Weil value in the
residual parameter. The argument uses the two possible indices separately.

For even special orthogonal groups and full even orthogonal groups without
a wing, `EvenBlocks.axis_zero` locates the nonzero restrictions using the
cuts of the chart. In the connected block case the parameter excludes the
split residual plane. In the full group that plane can occur, and the last
coordinate then has its own pair of opposite characters. They form the
residual standard parameter by `IsBlockSum`. Its temperedness passes to
the first character by `of_left`, then to the second by duality. The zero
weight has dimension zero in this case. Outside this exception the zero
weight carries the full residual parameter.

With a wing the completed cuts cover every coordinate and the zero weight
again has dimension zero. Both the connected and full group arguments
interchange the conclusions for the two signs when `wingAxis` negates the
last coordinate.

For quasi-split unitary groups, `UnitaryBlocks.standard_cases` gives zero
or a signed position of a general linear block. The equality of the kernel
of the quadratic character with the specified Weil subgroup transports
residual Weil values. On a block, `TemperedOppositeBlocks.unitary` applies
to the conjugate dual for any chosen quadratic Weil lift.
