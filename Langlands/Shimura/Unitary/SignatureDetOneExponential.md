# Exponentials in the determinant-one signature group

`signatureDetOneExp` sends a complex matrix \(A\) with trace zero and
\(A^\dagger=-A\) to the element of the determinant-one signature unitary group
whose matrix is \(\exp A\). Here \(\dagger\) is the adjoint for the signature
form. The adjoint commutes with the exponential of a single matrix, so
\((\exp A)(\exp A)^\dagger=(\exp A)(\exp(-A))=1\).

For the determinant condition, the curves \(t\mapsto \exp(tA)\) and
\(t\mapsto 1+tA\) have the same value and derivative at zero. The chain rule
gives the same derivative after taking their determinants. For the affine
curve that derivative is \(\operatorname{tr} A\) by
`Matrix.derivative_det_one_add_X_smul`. The function \(f(t)=\det(\exp(tA))\)
satisfies \(f(s+t)=f(s)f(t)\) because the two scalar multiples of \(A\)
commute. When the trace is zero, this law translates the zero derivative at the
origin to every \(t\). Hence \(f(1)=f(0)=1\), which is
`det_exp_eq_one_of_trace_eq_zero`.

The construction uses the determinant homomorphism in
`SignatureUnitaryCentralCover` and `AlgebraInvolution.apply_exp` from
`SimilitudeArchimedean`.
