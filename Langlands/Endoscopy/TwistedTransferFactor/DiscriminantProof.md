# Descent of the moving determinant from the algebraic closure

`discriminantInvariance` proves [DiscriminantStatement](Discriminant.md). It first establishes the determinant identity over the ground field, then applies it to both arguments of the discriminant quotient.

## Passage to a field extension

`det_intertwine` uses invariance of [the determinant modulo the kernel](../Weighted/LeviDiscriminantProof.md) under transport by a linear equivalence. An equivalence intertwining $a$ and $b$ also intertwines $1-a$ and $1-b$.

For a field extension $K/F$, `movingDet_extend` uses [compatibility of this determinant with scalar extension](../Weighted/ToralDeterminant.md). Two linear equivalences then identify the extended Lie algebra with the Lie algebra of the base change. First `Lie.kernelScalarExtension` passes from the tensor product to Lie vectors with coefficients in $K$. The inverse of `Lie.kernelBaseChangeLinearEquiv` passes from those vectors to the Lie algebra of the pulled-back scheme. Both identifications commute with the differential of the twisted adjoint. Pullback carries the inner automorphism at $p$ to the inner automorphism at the image of $p$.

## Geometric conjugacy and projection

Over the algebraic closure, `det_conj` applies the intertwining identity for twisted adjoints to the differential of the inner automorphism of a conjugator. `movingDet_geometric` descends the resulting equality by injectivity of the field inclusion.

The auxiliary projection carries a geometric conjugator to one downstairs by `Auxiliary.projBar_conj`. Translation by a rational point of the central kernel does not change the projection. Applying the ground-field equalities before taking normalized absolute values and square roots proves invariance of the quotient.
