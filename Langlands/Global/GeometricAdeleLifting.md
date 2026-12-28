# Lifting adelic points after geometric scalar extension

Consider a smooth surjection \(q:X\to Y\) of separated schemes of finite type
over a number field \(F\), with geometrically connected fibers. Suppose that
\(X\) is affine and has an adelic point. Write \(A\) for the adele ring.
Then every \(d\in Y(A)\) lifts through \(q\) after extending coefficients to
\(\overline F\otimes_F A\). The result `lift_adelic` concerns target points
coming from \(A\).

The input for `GeometricLocalTensor.lift_of_eventually` is an adelic point
of \(X\) mapping to \(d\) at almost all places. To find one, take separated
arithmetic models of both schemes. By `adelicSpreadSmoothOpen` the image of
\(X(A)\) in \(Y(A)\) is open for their spread topologies. The given adelic
source point makes this image nonempty.

The lemma `exists_eventually_eq_of_open` shows that every nonempty open set
in this target contains a point agreeing with \(d\) at almost all places.
Choose a point in the open set. Both it and \(d\) descend to a common
arithmetic level by finite type and enlargement of the two finite sets of
places. The map `fromLevel` to adelic points is continuous by the final
topology and the generic fiber homeomorphism. On that level the product
comparison identifies the topology with the product of local point topologies.

In the product, use the chosen point on a growing finite set of indices
and the components of \(d\) elsewhere. This net converges coordinatewise
to the chosen point, so some finite modification lies in the open set.
Away from the finite level and the finitely many modified indices, equality
on the completed integer ring implies equality over the completion.
`fromLevel_eq_at` checks this using the two projections of the generic fiber
pullback. Applying this argument to the open image supplies the required
adelic lift at almost all places. Finite patching completes the proof.
