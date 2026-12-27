# Changing the presentation of real elliptic transfer at the centre

`Cone.Presentation` records a bijection from smooth torus tests to a
test space \(Y\), a projection \(\pi:P\to T_d\), a weight
\(w:P\to\mathbb C^\times\), and evaluation on \(P\). Its compatibility
law says that the image of \(g\) takes the value \(g(\pi(b))w(b)\)
at \(b\). The examples `genuine` and `auxiliary` use the smooth test
equivalences of `RealComparisonTests`, with `liftSign` on the root
cover and the character \(\rho\) on the quadratic units respectively.

Take any subset \(S\) of regular torus points and choose a lift
\(\sigma(z)\) of each \(z\in S\). Fix a lift \(b\) of the central
element \(z_0\). `liftedRows` pairs source values \(O(f,z)\) with
evaluation of the target tests at \(\sigma(z)\).
`liftedEndpoint` uses the same two cone integrals as `Cone.endpoint`
and weights target evaluation at \(b\) by \(c\).

`lifted_iff` assumes that \(O(f,z)\) is the ordinary `regularTransfer`
times \(w(\sigma(z))\). Simultaneous exact interpolation on every finite
set of source and target tests then holds exactly when

\[
 p=cw(b)C,\qquad m=-cw(b)C,\qquad c=0\ \text{or}\ z_0\in\overline S ,
\]

where \(C\) is `Cone.factor` and \(p,m\) are the positive and negative
cone coefficients. No continuity condition on the choices of lifts
enters the assertion.

The proof transports the test samples through the bijection, acting
identically on the group side. Multiplication of each row by a nonzero
scalar preserves all finite linear relations between the samples, so it
preserves interpolation by `ArchCentral.Interpolates.iff_relations`.
This removes the regular weights. At the central lift the target
weight is \(cw(b)\). Now apply `Cone.interpolates_iff` and use \(w(b)\ne0\).
