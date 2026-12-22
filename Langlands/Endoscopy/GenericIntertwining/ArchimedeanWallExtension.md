# Extending an intertwiner across a wall fiber

Let \(a\) be a continuation of the Weyl integral with unitary inducing
representation \(\sigma\), and suppose that the height image lies in
\(\mathbb R H\). Given a regular parameter \(s\) of \(a\) and any
\(\nu\) with \(\nu(H)=s(H)\), `Continuation.onFiber` defines a smooth
intertwining operator at \(\nu\). Its linear map is the operator at
\(s\) read in the pictures at \(\nu\) and \(w\nu\).
`continuous_onFiber` proves continuity for the smooth topologies.
`inPicture_onFiber` identifies the result in arbitrary fixed pictures,
and `onFiber_eq` identifies it with \(a(\nu)\) when \(\nu\) is regular.

The construction uses the affine infinitesimal action of
`indDerivative_flatTransport`. Fix a Lie algebra element, an input and
the pictures at \(\nu,w\nu\). Consider the parameters
\[
   r(t)=\nu+t(s-\nu).
\]
At every regular \(r(t)\), `inPicture_eq_of_wall` gives the same linear
map \(A\) between these pictures. Differentiating the intertwining
identity at \(r(t)\) and transporting to the fixed pictures gives
\[
  A(tB+ C)=tD+E.
\]
Here \(C\) is the source infinitesimal action on the input at \(\nu\),
and \(E\) the target action on its image at \(w\nu\). The coefficients
\(B,D\) come from the variation in the directions \(s-\nu,w(s-\nu)\).
The identity holds at \(1\), and openness gives another value of \(t\)
different from \(1\). Subtraction and scalar cancellation give \(AC=E\).
This proves the infinitesimal identity at \(\nu\) without requiring
regularity at \(\nu\).

Flat transport preserves the compact action and is continuous in the
smooth topology. Hence `IntertwinesLieFrechet.equivariant` applies and
proves equivariance under the entire group. This argument extends a
regular value in directions tangent to its wall fiber. It makes no
assertion about singularities in the transverse coordinate.
