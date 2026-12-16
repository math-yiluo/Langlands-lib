# Plane cylinders under a change of coefficient

The plane fixing the first vector of the Hermitian frame is common to
all invertible first coefficients. `framePlaneInclusion` realizes its
adelic isometries inside the ambient group for a new coefficient. This
module compares the ball parameters of that inclusion.

`framePlaneParameters_val` follows from the two coordinate formulas
`frameBallPivot_apply` and `frameBallRadical_apply`. In each formula the
parameter mixing the first coordinate with the other two is zero. Every
term involving the first coefficient thus vanishes. The underlying
linear equivalences agree even before restricting to small radii.

`frameFiniteProjection` evaluates the inverse finite isometry on a vector.
Using `frameRepresentative_zero` and `frameRepresentative_coeff`, the
orbit projections at zero and at the coefficient split into products of
`frameBallProjection` with this finite projection. The formula at zero
uses invertibility of the coefficient.

`framePlaneBallMass` measures, on the stabilizer for a fixed source
coefficient, the intersection of a restriction $D$ with the preimage of
the inverse real parameter ball. `framePlaneBallMass_eq` identifies the
corresponding cylinder mass for an inclusion into another ambient group.
It takes $D$ to be the preimage of the specified subgroup at the finite
places. Equality of the real restrictions follows from the underlying
linear equivalences by moving inversion to the other side of the
membership equation. No invariance assumption on the measure is needed.
