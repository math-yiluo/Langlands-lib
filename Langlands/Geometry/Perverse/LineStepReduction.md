# Reduction to a relative affine line

`weightSubquotients_of_lineStep` reduces the real-weight subquotient
statement to `LineStep` from `HeartDetection`. The latter asks for
passage of the compact-support test criterion from a scheme and its
finite extensions of scalars to a relative affine line. The induction
in `HeartDetectionInduction` then supplies the criterion on every
realized perverse object.

For the other half of `TestDetection`, middle duality takes a perverse
object to another perverse object. By `dualRealization`, realizing the
second object gives the Weil dual of the first realization. Transporting
the criterion across this isomorphism proves `testDetectionOfHeart`.

The same duality comparison supplies the hypothesis of `squareBoundsOfDual`
for all arithmetic complexes. Thus `squareBounds` gives both directions
of weight comparison with the external square. Applying the reduction
of `AffineRealization` combines these two results with affine vanishing.
The argument for the relative line itself is a hypothesis here.
