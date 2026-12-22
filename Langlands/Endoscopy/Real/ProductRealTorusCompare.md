# Detecting the full orthogonal Weil class on the unit circle

Assume `Discrete D x k` and an angular factorization of the same sum $x$ with orthogonal part $\gamma$ of dimension $s.\mathrm{NO}$. For a compact torus cocycle $c$, `Cartan.TorusCocycle.lift_class_iff_circle` identifies the following conditions.

* The normalized orthogonal lift of $c$ and $\gamma$ are conjugate as general linear representations of the real Weil group.
* Their matrix traces agree on the unit circle in the complex subgroup.

The discreteness and factorization hypotheses matter here. Restriction to the circle alone would lose the radial part of a general Weil character, as well as the values on the other component.

## Proof

The unit part of a complex unit $z$ is $z/|z|$. On the complex subgroup the standard row representatives in `ProductRealRows` have the same trace at $z$ and its unit part. For the planes this follows by evaluating the angular character, and for a line the trace is one. Summing gives `Discrete.trace_complex`. Taking the even projection from `AngularFactors.project` then gives `AngularFactors.trace_complex` since taking the unit part commutes with negation and the embedding twist is trivial on the complex subgroup.

For the torus lift, each corrected coordinate is trivial on the positive real radius by `CircleCocycle.res_fixed`. Thus `lift_unitPart` gives the same reduction to the unit circle. The remaining Weil component is handled by `AngularFactors.trace_odd` from `ProductRealLineTrace` and `lift_trace_odd` from `ProductRealTorusLift`. Equality on the circle now implies equality on both components, so `weilTrace_iff` gives conjugacy. The converse is invariance of trace.

`lift_class_iff` combines this equivalence with the signed spectrum criterion. `exists_lift` takes the ordered chamber weights to exhibit a matching lift, and `lift_class_congr` proves invariance of its general linear class under dual torus conjugation. These statements do not distinguish conjugacy classes separated only by orthogonal orientation.
