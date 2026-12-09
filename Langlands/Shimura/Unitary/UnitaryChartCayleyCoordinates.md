# The multiplier-one Cayley chart

For the volume comparison in item U6, the local unitary centralizer embeds as the multiplier-one subgroup of the corresponding similitude centralizer. The tangent basis of the unitary centralizer extends to a basis of the similitude centralizer by adding the vector with scalar unit part \(1/2\) and multiplier part \(1\).

The similitude construction uses the \(E\)-algebra structure on \(A\) induced through \(K\). The involution is linear for this action because CM conjugation fixes the image of \(E\) in \(K\). Restricting scalars gives the same rational involution, so the existing similitude Cayley chart applies to the centralizer of the given point.

The similitude Cayley chart has multiplier \((1+t/2)^2\) in the extra coordinate \(t\). On a ball of radius less than \(\lVert 4\rVert\), multiplier one forces \(t=0\). Inserting the zero coordinate preserves the norm, and this slice inherits the Cayley chart's multiplication and inverse-multiplication estimates. The closed embedding gives compactness of the images of compact coordinate sets and pulls back the neighbourhoods of the identity.

These neighbourhoods realize the small Cayley boxes in `UnitaryTangentVolume.IsAssociatedHaar`. Kottwitz describes compatible Haar measures via an inner twist and verifies compatibility in the regular case by conjugation of the centralizers. [Kottwitz 1986, pp. 239 and 243–244](https://www.numdam.org/item/CM_1986__60_2_237_0/).
