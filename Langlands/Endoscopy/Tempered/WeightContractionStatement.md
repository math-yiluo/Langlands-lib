# Contraction by diagonal weights

`Langlands.Endoscopy.Tempered.WeightContractionStatement` isolates a
linear algebra step for descent on a shell in the local character
expansion used in AGIKMS, Appendix D.4, pp. 188–189. Its formulation
allows the matrix entries to lie in an extension of the scalar field.

Let \(Y\) be an \(F\)-vector space with a group action. Fix a linear map
\(C\) from \(Y\) to square matrices over an \(F\)-algebra field \(E\)
with finite index set \(I\), and weights \(d:I\to\mathbb Z\). Let
\(M\) be a matrix subring containing the diagonal projector onto each
set of axes of one weight. Suppose \(p\in F^\times\) has distinct
integer powers and \(pM\subseteq M\). Assume that \(g\) acts in these
coordinates by
\[
  C(gz)_{ij}=p^{d_i-d_j}C(z)_{ij}.
\]

Write \(L=C^{-1}(M)\). If \(x\in L\) and every nonzero entry of \(C(x)\)
strictly raises weight, then \(p^{-1}(gx)\in L\). Also, for every
\(r\in L\), the coset \(g^{-1}r+L\) contains a vector \(u\) whose
nonzero matrix entries all strictly raise weight. No condition on the
bracket is needed in this step. In applications the positive weight
condition places \(u\) in the tangent space to the orbit of \(x\).
