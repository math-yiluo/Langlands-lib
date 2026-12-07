# A faithful matrix representation for a positive involution

Let \(A\) be a finite-dimensional real algebra with a positive involution
\(\sigma\), in the sense of positivity of the trace of left multiplication
by \(\sigma(x)x\) for \(x\ne0\). The module `Langlands.Algebra.PositiveInvolutionMatrix`
implements the regular representation as an algebra homomorphism
`AlgebraInvolution.regularMatrix`. It is injective and takes \(\sigma\)
to the matrix adjoint.

The proof uses the symmetric real bilinear form
\[
(x,y) \longmapsto
\tfrac12\bigl(\operatorname{tr}L_{\sigma(x)y}+
             \operatorname{tr}L_{\sigma(y)x}\bigr).
\]
The two summands agree on the diagonal, where positivity makes the form
positive definite. Anti-multiplicativity gives
\(\langle x,L_{\sigma(a)}y\rangle=\langle L_a x,y\rangle\) by associativity
in each summand. In an orthonormal basis the identity becomes the matrix
adjoint relation. Evaluation of left multiplication at \(1\) gives
faithfulness.

This is the regular-representation construction used to realize the
positive involution in the setting of Wallach, *Real Reductive Groups I*
(Academic Press, 1988), §2.1.1 and Lemma 2.1.5. The symmetric form above
derives the matrix adjoint directly from the trace positivity used in
`Langlands.Algebra.PositiveInvolution`.
