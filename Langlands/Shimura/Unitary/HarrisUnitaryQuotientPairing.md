# The smooth pairing on a compact norm-one quotient

`harrisUnitarySmoothToL2` sends a smooth function on the left quotient to
its class in \(L^2\) for the supplied finite Borel measure. Smoothness in
the exponential chart gives continuity. If nonempty open sets have
positive measure, the map to \(L^2\) is injective.

`harrisUnitarySmoothPairing` is the pullback of the \(L^2\) inner product
with its arguments in the order that makes the first argument linear.
The pairing is definite under the positive-open-measure condition.
Measure-preserving right translation agrees in \(L^2\) with composition
by the quotient translation, a linear isometry. The pairing is
therefore invariant under simultaneous right translation by that element.

`harrisUnitarySmoothPairing_realRightAction` differentiates this identity
along the norm-one exponential curve. Compactness bounds the derivative
integrand by a constant, so differentiation commutes with integration
against the finite measure. The two derivative terms give the
skew-adjointness relation for the real infinitesimal right action.
