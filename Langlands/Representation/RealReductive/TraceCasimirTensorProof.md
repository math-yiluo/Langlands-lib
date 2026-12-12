# Proof of invariance of the trace Casimir tensor

`traceCasimirTensor` moves each real sign between the two tensor factors to prove
symmetry. For Lie algebra invariance it expands the bracket in the orthonormal
basis. The coefficient of `aⱼ ⊗ aᵢ` is the weighted sum of the two opposite entries
of the bracket matrix, which vanishes by `sign_mul_lieTraceForm_antisymm`. The
calculation extends from real Lie algebra elements by complex linearity.

For compact adjoint invariance, the matrix of `Ad(k)` is orthogonal for
`lieTraceForm`. It respects the sign decomposition since `Ad(k)` preserves the
Cartan decomposition. Its weighted row products are therefore diagonal with the
original signs. Expanding the adjoint transforms in the tensor sum gives exactly
these weighted products. The tensor is the one needed for the Wigner argument
used by Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, §7, proof of
Proposition 12, printed p. 616.
