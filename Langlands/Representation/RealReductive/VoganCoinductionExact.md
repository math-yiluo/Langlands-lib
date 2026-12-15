# Exactness of coinduction for a theta-stable parabolic

For coefficient spaces in `max u w`, `Coinduced.surjective` proves that any
commuting square of counits for `Q.coinductionMap` with surjective coefficient
intertwiner has surjective intertwiner on the right adjoint values.
`coinduction_exact` deduces exactness at each positive degree of a termwise
right adjoint complex where the coefficient complex is exact.

The construction `Coinduced.realization` identifies each witnessed right
adjoint value with the space of compact finite coinduced functions. Its
forward map is the transpose of the counit, with bijectivity from uniqueness
in both universal properties. In these coordinates a map in the commuting
square acts pointwise by the coefficient map, since it intertwines the
ambient enveloping action.

A surjection of coefficients admits a compact Levi equivariant section by
`KFiniteDual.isSemisimpleModule` and the module lifting property. In PBW
coordinates given by the opposite nilradical, `Coinduced.oppositeLift` applies
this section pointwise. The compact Levi preserves the opposite nilradical,
so this lift is equivariant for that group and carries finite vectors to finite
vectors. `complementLift_section` gives the section identity on all arguments
of the coinduced functions. The section itself only needs compact equivariance.

Finally, `coinductionKernels` identifies the kernel of the next differential
as a right adjoint value on the corresponding kernel. Restricting the target
of the preceding differential to that kernel gives a commuting square to
which the surjectivity result applies. The opposite inclusion follows from
the cochain identity.
