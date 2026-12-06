# Norm-one restrictions of the origin alternating map

The twisted evaluations at all real frames and finite adelic points
determine a fixed-level coefficient tensor. The real chart is surjective,
the coefficient action in each frame is invertible, and scalar smooth
functions are determined by their values. Evaluating a norm-one slice at
the identity recovers the twisted value at its chosen frame.

`cmHarrisFullUntwistedSectionSlice` postcomposes a global form on the
translated ball with the inverse coefficient action of the frame. The
restriction of the origin alternating map is `harrisFormCochain` of this
untwisted form. To prove this, evaluate both cochains on real Lie tuples
and apply the norm-one tensor evaluation at a group element \(h\). A
change of frame by the image of \(h\) identifies the translate of the
origin with the point \(h\cdot o\) and identifies their tangent frames.
Extensionality for the real form of the Lie algebra gives equality on
complex Lie tuples.

The resulting norm-one cochain is relative for the norm-one stabilizer
pair. Its horizontality and the horizontality of its differential follow
from the corresponding form and exterior derivative. Equivariance
follows from the compact action formula for `harrisFormCochain`.
