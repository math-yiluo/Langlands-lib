# Complex coordinates of the archimedean tangent Lie algebra

Let \(F\) be a number field and \(G\) an affine group scheme over \(F\)
with a smooth relative dimension. The real tangent Lie algebra at the
identity of \(G(F_\infty)\) is linearly identified with
\(F_\infty \otimes_F \operatorname{Lie}(G)\) by
`tangentKernelTensorEquiv`. The right side has its real scalars through
`realAlgebra F`. The map first takes the dual-number tangent of a smooth
curve and then applies the inverse of `Lie.kernelScalarExtension`.
`tangentKernel_lie` and `Lie.kernelScalarExtension_lie` give bracket
preservation. Tensoring this equivalence with \(\mathbf C\) over \(\mathbf R\)
gives `complexifiedTangentTensorEquiv`. Naturality follows from the
dual-number tangent of a composed curve and compatibility of the
differential with scalar extension. The complexified naturality proof
checks pure tensors and extends by additivity.

For each complexified infinite place `v`, `complexifiedPlaceGroup F G v`
is the base change of \(G\) to the universe lift of \(\mathbf C\) via the
embedding determined by `complexifiedPlaceAlgebra F v`. The place field
gives one factor for each real place and two for each complex place.
`ComplexifiedPlaceLie F G v` is the Lie kernel of this base-changed group
with scalars restricted to \(\mathbf C\). On a morphism,
`complexifiedPlaceLieMap` takes the differential of the corresponding
base-changed morphism.

`complexifiedTangentCoordinates` is the complex linear equivalence from
the complexified tangent algebra of \(G(F_\infty)\) to the product of the
`ComplexifiedPlaceLie F G v`. It applies `complexifiedTangentTensorEquiv`,
splits the coefficient algebra with `complexifiedAdeleTensorCoordinates`,
and then uses `Lie.kernelScalarExtension` and the inverse of
`Lie.kernelBaseChangeLinearEquiv` in each place. The corresponding
bracket comparisons make the result bracket-preserving in every
coordinate. The naturality of these linear comparisons identifies the
complexified tangent of a morphism with its placewise differentials.
Consequently the image of the tangent map is identified with the product
of the images of those differentials. Each placewise preimage can be
chosen independently and assembled using the inverse of the source
coordinate equivalence.
