# Congruence of sections of a Hermitian matrix model

`coefficientEquiv` uses an involution-compatible ring equivalence and its inverse on the
matrix entries of determinant-one isometries. Applied to the tensor unit isomorphism
\(S \otimes_R R \cong S\), it identifies sections of `RingModel.groupScheme` with the
determinant-one isometries over the coefficient algebra \(S\).

`baseChangeMatrixEquiv` uses the pullback point correspondence and the affine point
equivalence of the model. The section comparison follows from its entrywise naturality.
For an ideal \(I\) of the base ring \(R\), Mathlib's tensor quotient equivalence identifies
\(S \otimes_R (R/I)\) with \(S/IS\). Thus `baseChangeSectionHom_quotient_eq_iff` identifies
equality after reduction with membership of every matrix entry difference in \(IS\).
