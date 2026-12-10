# The imaginary trace pairing in rectangular coordinates

The constant real bilinear form `signatureBoostTraceForm` on rectangular
complex matrices is \(\omega(U,V)=\operatorname{Im}\operatorname{tr}(U^*V)\).
The theorem `signatureBoostTraceForm_fderiv_action` says that the derivative
of each split-signature action map preserves \(\omega\).

On matrices of negative frames, the proof uses the form
\(\operatorname{Im}\operatorname{tr}(U^*JV)\). Multiplication by a
signature-preserving matrix on the left preserves this form. Multiplication
by a unitary on the right also preserves it, by cyclicity of trace.
Along the equation \(Q^*JQ=-1\), differentiation shows that \(Q^*JV\) is
skew-Hermitian for a tangent vector \(V\). Pairing \(V\) with \(QK\) for
skew-Hermitian \(K\) then gives zero, since the trace of the product of two
skew-Hermitian matrices is real.

The derivative of the Hermitian section has upper block \(U\) and lower block
the derivative of the Hermitian square root. The latter is Hermitian because
conjugate transpose is real-linear. Consequently the imaginary part of the
lower-block trace vanishes and the pullback is \(\omega\). Finally, the
product and chain rules applied to \(gQ(B)=Q(g\cdot B)v\) give the derivative of
the normalized section together with a term of the form \(QK\). The derivative
of \(vv^*=1\) gives the skew-Hermitian property of \(K\), so the extra term
pairs to zero.
