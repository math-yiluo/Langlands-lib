# A uniform weight bound for determinant moments

`jacquetMomentVanishing` proves `JacquetMomentVanishing` by transferring
the twisted derivatives to the determinant coefficient.

## The finite-dimensional bound

Let \(E\) be the finite-dimensional coefficient space and \(A=d(D)\)
the infinitesimal left translation by the grading element. In
`product_weight_bound` the endomorphism \(L(B)=[A,B]\) acts on
\(\operatorname{End}_{\mathbb C}(E)\) viewed as a real vector space.
Choose an integer \(m\) above an upper bound for its finite set of
real eigenvalues. If \([A,Y_i]=w_iY_i\), the commutator product rule
shows by induction that the reverse product \(Y_{i_s}\cdots Y_{i_1}\)
has weight \(w_{i_1}+\cdots+w_{i_s}\). A nonzero product would be an
eigenvector, so the product is zero whenever the weight exceeds \(m\).

## Transferring the derivatives

At an exponent \(x\) of absolute convergence for all sections,
`integralFunctional` and `jacquetIntegralWhittaker` give a Whittaker
functional \(J\). Its continuity on the smooth induction follows from
`continuous_of_integral`. For any such continuous Whittaker functional,
`whittaker_indDerivative` differentiates the identity
\[
  J(\pi_x(a_i(t))H)=\chi(a_i(t))J(H)
\]
at zero, using `HasLieDerivativeFrechet.hasDerivAt` on the left. This
gives \(J(d\pi_x(X_i)H)=\psi_i J(H)\).

For \(y=x+4j\rho_P\), `momentMul` sends \(e,F\) to the product section
\(eF\) at \(x\). The ordinary integrand of \(eF\) is the weighted
integrand of \(F\) at \(y\), proving integrability. The product rule
`indDerivative_momentMul` applied to the differentiated identity gives
\[
 J(e(d\pi_y(X_i)-\psi_i I) F)=J((-d(X_i)e)F).
\]
`transfer_word` iterates this formula, moving the outermost derivative
first and producing the reverse product on the coefficient. The Lie
identity `IsTranslationSpace.leftDerivative_lie` applied to \(D,-X_i\)
gives \([A,-d(X_i)]=w_i(-d(X_i))\). The bound above therefore forces
the resulting coefficient to vanish. The integral is zero by linearity.
