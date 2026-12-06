# The exponential Lie model of the determinant-one unitary group

`signatureDetOneMatrixGroup n r` embeds the kernel of the circle-valued
determinant into the units of \(M_n(\mathbf C)\). The embedding
`signatureDetOneMatrixEquiv` is a multiplicative homeomorphism onto this
subgroup. Membership is given by the two closed equations
\[
A\sigma(A)=1,\qquad \det A=1,
\]
where \(\sigma\) is the adjoint for the diagonal signature form.

`mem_signatureDetOneLie_of_hasDerivAt` differentiates both equations at the
identity. The adjoint is real-linear, so the first equation gives
\(X+\sigma(X)=0\). For the second, the proof obtains the complex Fréchet
derivative of the determinant at the identity by computing its restriction
to every line \(1+tX\). The derivative on that line is \(\operatorname{tr}X\)
by `Matrix.derivative_det_one_add_X_smul`. Restricting scalars gives the same
derivative along the real parameter curve.

`signatureDetOne_lieSubmodule` applies these equations to the matrix
exponential. The reverse inclusion follows from `signatureDetOneLieCurve`
in [SignatureDetOneLie](SignatureDetOneLie.md), whose ambient matrix is
\(\exp(tX)\). The closed-subgroup theorem for linear groups then supplies
`isExpLieAlgebra_signatureDetOne` for the real subspace of traceless
skew-adjoint matrices.
