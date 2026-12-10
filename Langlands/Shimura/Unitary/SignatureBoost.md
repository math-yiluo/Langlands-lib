# Hermitian representatives in split signature

Let \(B\) have rows indexed by \(\alpha\) and columns indexed by \(\beta\).
On the direct sum indexed by \(\alpha\sqcup\beta\), the signature form
`signatureSplitForm` is \(J=\operatorname{diag}(1,-1)\). Define

\[
D=(1+B^*B)^{1/2},\qquad A=1+B(1+D)^{-1}B^*,\qquad
P(B)=\begin{pmatrix}A&B\\ B^*&D\end{pmatrix}.
\]

`signatureBoostLower` uses the nonnegative square root in the continuous
functional calculus. `signatureBoostUpper_mul` factors \(D^2-1\) as
\((1+D)(D-1)\) to give \(AB=BD\). This equation and
\((1+D)(1+D)^{-1}=1\) then give \(A^2=1+BB^*\).

`signatureBoostMatrix_mul_form_mul` expands \(P(B)JP(B)\) by blocks.
The two square identities give the diagonal blocks of \(J\), and
\(AB=BD\) and its adjoint give the zero blocks. `signatureBoostUnit`
uses the resulting inverse \(JP(B)J\). Both diagonal blocks are
positive definite. For `signatureBoostMatrix_posDef`, the Schur
complement \(A-BD^{-1}B^*\) is \(A^{-1}\), as is seen by multiplying by
\(A\) and using the same block identities. The Schur complement criterion
gives positive semidefiniteness, and invertibility gives positive
definiteness.
