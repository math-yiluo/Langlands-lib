# Ordinary two-test presentation with outside invariance

`kpJointOrdinaryRoot` attaches the left compact invariant archimedean factor `kpJointArchRoot` to the selected ordinary finite tests, extended by the integral subgroup indicators at all remaining finite places. Its construction takes local constancy and compact support of the resulting finite tensor as hypotheses.

When the outside places are tame, `kpJointOrdinaryRoot.outside` proves left invariance by the outside spherical groups. In the finite product coordinates the tensor is supported on the image of `kpJointLinearMap` and its value there depends only on the selected factors, by `kpJointTensorPullback.linear`. Left multiplication in the outside factor therefore preserves the tensor on the image. It preserves its complement as well, by multiplication by the inverse. The adic comparison sends an outside spherical element to an integral coordinate, and `kpJointLinearMap_tail_single` identifies the resulting translation with the ordinary one-place action. Such a translation leaves the infinite variable unchanged.

For compatible comparison maps on completions, with the indicated Haar measures and compact additive adelic quotient, `kpAmbientTest.two_tests` writes the selected ambient operator as
$$
 B = a\,R(p)R(v)^* .
$$
Both factors are adelic tests invariant on the left by the standard compact at infinity. The first is the root tensor just constructed and is left fixed outside the selected places. To obtain the formula, `kpAmbientTest.selected_finite` separates the finite integral and the compressed correlation. `kpJointRootTensor.square` turns these into the action of the first tensor followed on the right by the adjoint of the infinite factor. `kpJointRootTensor.right_factor` replaces this adjoint with the one for the second tensor. The scalar incorporates the finite mass, the change of product Haar measure and the reciprocal conjugate of the subgroup normalization. This is the form needed in `OrdinaryJointCutoffExpansion`.
