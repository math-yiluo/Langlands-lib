# Orthonormal eigenbases of elliptic signature similitudes

Let \(J = J_{n,r}\) be the diagonal signature matrix `signatureMatrix n r` and
\(s(X) = J X^{*} J\) the adjoint `signatureAdjoint n r` for the Hermitian form
\(\langle v, w\rangle = v^{*} J w\) on \(\mathbb C^n\). A similitude with multiplier
\(c \neq 0\) is a matrix \(g\) with \(g\,s(g) = c\). This file shows that a
semisimple similitude whose eigenvalues all satisfy \(|z|^2 = c\) is diagonalized
by a basis that is orthonormal for the form up to signs. The construction is linear
algebra and comes from no particular source. It is the matrix step behind the
statement that an elliptic semisimple element of a unitary similitude group lies in
a maximal torus that is compact modulo the centre.

## Main results

- `exists_unit_mul_eq_diagonal_of_isSemisimple`: a complex matrix whose linear map
  is semisimple satisfies \(g U = U \operatorname{diag}(d)\) for some invertible
  \(U\) and some \(d\). This repackages the Library's
  `exists_eigenbasis_of_isSemisimple`.
- `charpoly_roots_eq_of_mul_eq_diagonal`: if \(g U = U \operatorname{diag}(d)\)
  with \(U\) invertible, the roots of the characteristic polynomial of \(g\),
  counted with multiplicity, are the entries of \(d\).
- `signatureAdjoint_eq` from `SignatureCentralizerTraceForm`: \(s(X) = J X^{*} J\), true by definition.
- `conjTranspose_mul_signature_mul_of_similitude`: a similitude with multiplier
  \(c \neq 0\) satisfies \(g^{*} J g = c J\).
- `eq_of_frame_entry_ne_zero`: if \(g U = U \operatorname{diag}(d)\), all
  \(|d_i|^2 = c\) and the entry \((U^{*} J U)_{ij}\) is nonzero, then
  \(d_i = d_j\). Comparing entries of \(U^{*} g^{*} J g U = c\,U^{*} J U\) gives
  \(\bar d_i d_j = c = \bar d_i d_i\).
- `exists_signature_orthonormal_eigenbasis`: if \(g\,s(g) = c \neq 0\), \(g\) is
  semisimple and every root \(z\) of its characteristic polynomial has
  \(|z|^2 = c\), then there are an invertible \(U\), eigenvalues \(d\) with
  \(|d_i|^2 = c\) and signs \(b\) with \(g U = U \operatorname{diag}(d)\) and
  \(U^{*} J U = \operatorname{diag}(\pm 1)\), the sign at \(i\) being \(+1\)
  exactly when \(b_i\) holds.
- `conj_diagonal_mul_conj_diagonal`:
  \((U \operatorname{diag}(v) U^{-1})(U \operatorname{diag}(w) U^{-1}) = U \operatorname{diag}(v w) U^{-1}\).
- `signatureAdjoint_conj_diagonal`: if \(U^{*} J U = \operatorname{diag}(\pm 1)\),
  then \(s(U \operatorname{diag}(w) U^{-1}) = U \operatorname{diag}(\bar w) U^{-1}\).
  So for \(|w_i| = 1\) the matrix \(U \operatorname{diag}(w) U^{-1}\) is unitary for
  the form.

## Proof of the eigenbasis theorem

Start from any diagonalization \(g U_0 = U_0 \operatorname{diag}(d)\). Group the
indices by the value of \(d\). The proof reindexes \(\operatorname{Fin} n\) as the
sigma type over the set of distinct eigenvalues, using `Equiv.sigmaFiberEquiv`, and
reads matrices in this order through `Matrix.reindexAlgEquiv`. The Hermitian
invertible matrix \(H = U_0^{*} J U_0\) is then block diagonal, because
`eq_of_frame_entry_ne_zero` says that its entries between different eigenvalues
vanish. The Library's `exists_pairedBlock_sign_normalForm`
(`Langlands.LinearAlgebra.HermitianPairedBlockNormalForm`), applied with the identity
pairing, gives a block-diagonal invertible \(P\) with
\(P^{*} H P = \operatorname{diag}(\pm 1)\). Since \(P\) is block diagonal, it
commutes with \(\operatorname{diag}(d)\). The matrix \(U = U_0 P\), read back in
the original order, therefore still diagonalizes \(g\) with the same \(d\), and
\(U^{*} J U = P^{*} H P\) is a diagonal sign matrix.
