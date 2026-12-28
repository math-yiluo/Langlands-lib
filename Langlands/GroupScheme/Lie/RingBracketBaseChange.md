# The tangent Lie bracket under a change of base ring

Let \(R\to S\) be a map of commutative rings, \(G\) an affine group
scheme over \(R\), and \(A\) an \(S\)-algebra with compatible \(R\)-algebra
structure. `ringBaseChangeLieEquiv` is the \(A\)-linear Lie equivalence
from the tangent Lie algebra of \(G_S\) at the identity with coefficients
in \(A\) to that of \(G\) with the same coefficients. Its underlying
linear map is `kernelBaseChangeLinearEquiv` from `Lie.BaseChange`.
The bracket on each side is the convolution bracket of `Lie.AffineBracket`
transported to the kernel of reduction on dual-number points.

This comparison applies in particular to the maps from a valuation ring to
its fraction field and residue field. The latter application is why it is
useful to avoid any flatness hypothesis. The proof of
`kernelBaseChangeLinearEquiv_lie_ring` uses the following characterization
of the bracket by the group law.

Take an \(S\)-algebra \(B\) and an \(S\)-algebra map \(i:A\to B\).
For a tangent vector \(x\) and a square-zero element \(t\) of \(B\),
write \(x_t\) for the point obtained by sending the dual variable to
\(t\) and coefficients along \(i\). For square-zero \(\delta,\epsilon\)
in \(B\), `Lie.commutator_dualLift` gives

\[
 [x,y]_{\epsilon\delta}
   = y_\delta^{-1} x_\epsilon y_\delta x_\epsilon^{-1}.
\]

Apply the pullback equivalence on \(B\)-points to this formula for
\(G_S\). By `affineBaseChangeEquiv_naturality`, placing a tangent in
any of the three directions commutes with this equivalence. It also
respects multiplication and inversion. The same formula for \(G\)
therefore identifies the two proposed brackets after placing them in the
mixed direction. An injective coefficient map induces an injection on
points by [`TwistedFixed.affineMap_injective`](../TwistedFixedLift.md),
which checks equality on each coordinate.

Finally take \(B=A[\delta,\epsilon]/(\delta^2,\epsilon^2)\), implemented
as dual numbers over dual numbers. The map sending the dual variable to
\(\epsilon\delta\) is injective since the constant and mixed coefficients
recover both input coefficients. This proves bracket preservation.
