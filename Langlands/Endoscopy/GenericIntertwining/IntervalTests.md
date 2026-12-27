# Whittaker equations from the interval between two chambers

This conditional form of the reduction of AGIKMS v3 §§2.1–2.3 uses
the common-Levi decomposition in Appendix A.6, p. 151. Its endpoints
are the inducing chamber \(P\) and the target chamber \(T\) pulled back
by the chosen lift. The interval consists of the chambers \(R\) satisfying
\[
 d(P,T)=d(P,R)+d(R,T).
\]

`IntervalTests` fixes a functional on the induced space at each chamber
and parameter, with the specified endpoint values. Only the interval
enters the comparisons. Each adjacent step \(Q\to R\) going outward
within that interval has a coefficient relation with the forward
dual-weight gamma product divided by the field constant for
`edgeFields Q R`. Its domain contains a neighborhood of the comparison
point \(s\). For a zero-length interval the endpoint conditions require
the two functionals to agree.

`ChamberDistance.triangle` follows by induction along neighbors using the
one-step change of distance. `IntervalTests.pathTo` chooses a predecessor
of \(R\) one step closer to \(P\). The triangle inequalities through the
predecessor and through \(R\) imply that the predecessor is in the same
interval. Induction constructs a minimal path with matching tests.
`fields_step` keeps the list of fields a permutation of those of the
crossed labels. For a standard source Levi, `fields_end` identifies the
endpoint list with that of the original lift.

`ReflectedLine.ordinary_of_interval` and
`ReflectedLine.exceptional_of_interval` apply this construction to the
Jacquet tests in Theorem 1.8.1. They use a signed frame, a reflected
line, additive overlaps, transport of the Euler data and an enumeration
of the signed inversions without repetition. The comparison on each
adjacent pair is an input. The path and the permutation from its field
lists to the frame's fields are proved. In the determinant-minus-one
case the residual tests are transported back to the original frame,
retaining the original normalized operator and the action of
\(L(\varepsilon)\) on the source.
