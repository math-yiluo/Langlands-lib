# Extremal circle weights in the Harris tangent tensor

The compact source in the relative cochain comparison is a tangent
exterior power tensored with a finite-dimensional representation.
`harrisUnitaryTangentTensorCircle` restricts this tensor action to the
diagonal circle at the distinguished archimedean place.

Write \(m\) for the sum of the positive tangent weights, and suppose
the coefficient representation has no circle weight above \(l\).
In every exterior degree the tangent weights are bounded above by
\(m\). The tensor weight space above \(m+l\) therefore vanishes.
If the circle exponents are distinct, the tangent weight space at
\(m\) has dimension one in degree \(n-1\) and dimension zero in all
other degrees. At \(m+l\) the tensor weight space has the dimension
of the coefficient weight space at \(l\) in degree \(n-1\), and is
zero in all other degrees.

The proof uses the exterior weight basis and the coordinate
description of tensor weight spaces in `TensorCircleWeights`.
This is the exterior-tensor weight comparison in Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., II.5.3, printed p. 41, evaluated on the
Harris diagonal circle.
