# Descent of fixed-level Harris CM cochains

A relative cochain gives a differential form on each real frame and
finite adelic slice of the translated ball cover. Evaluating a
coefficient tensor after a stabilizer action is the same as evaluating
at the right-translated real frame. For a positive scalar the adjoint
action on the cochain arguments is the identity. Its diagonal
coefficient action therefore fixes the cochain values.

The norm-one factor of a positive change of frame acts on the ball and
its derivative carries the tangent frame to the translated tangent
frame. In the twisted evaluation formula the scalar factor disappears
by the preceding invariance. The finite-level and rational covariance
identities give the transformation law for the equivariant sheaf.
Local smoothness uses the smooth slice form and its constancy on a
finite level coset in the same real frame.

These forms define the complex-linear map `cmHarrisFullCochainSection`
in each degree. On a neighborhood in the ball the slice of a global
form agrees with `cmHarrisFullCochainFormOnSlice`, so the exterior
derivative identity for that form proves compatibility with the
global-sections differential.
