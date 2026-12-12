# Invariant derivatives on the smooth test domain in \(L^2\)

`RealReductiveGroup.invariantTestDerivative` is the action of
\(1\otimes Y\) in the complex enveloping algebra on smooth test functions.
Its value at \(g\) is the derivative at zero along \(g\exp(sY)\).
The derivative is local, so its topological support lies in the support
of the input function.

The equivalence `smoothTestL2Equiv` identifies the test functions with
their image in \(L^2\) for a measure positive on open sets.
`invariantTestL2Derivative` transports the invariant derivative to this
submodule. For a right-invariant Borel measure finite on compact sets,
the derivative is skew-symmetric. The proof writes the \(L^2\) pairing
as the integral of a product with a complex conjugate, applies invariant
integration by parts, and uses that invariant differentiation commutes
with conjugation.
