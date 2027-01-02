# Contraction of a conjugated frame on the parabolic quotient

`parabolicContraction` proves
[`ParabolicContractionStatement`](ParabolicContraction.md).
Let \(G\) be a smooth affine connected reductive group over a number
field \(F\), with parabolic \(Q\), geometric unipotent radical \(U\)
and smooth rational Levi \(M\). Write \(L\) for the tangent map at the
identity of \(M(F_\infty)\to G(F_\infty)\). For a matrix representation
\(\rho\), let \(B\) be `weightedTangentPairing`. Take any finite family
\(X_i\) with signed reconstruction
\[
  Y=\sum_i\epsilon_i B(Y,X_i)X_i,
  \qquad \epsilon_i=-1\ \text{on }J,\quad \epsilon_i=1\ \text{elsewhere}.
\]
The proof uses this identity for the supplied family, without requiring
linear independence or a choice of maximal compact subgroup.

## Conjugating the frame

`trace_conjugate` differentiates the composite of a matrix representation
with conjugation. The chain rule identifies this with evaluating the
matrix differential on the conjugated tangent vector. Simultaneous matrix
conjugation preserves the trace of the product by
`trace_matrixDifferential_conj`.

To work with the pairing as a bilinear form, use `traceForm` on the
family of place representations, each repeated with its local degree
(once at real places and twice at complex places).
The calculation using `matrixDifferential_placeMatrix` and
`algebraTrace_infiniteAdeleRing` identifies this form \(B\) with the
weighted pairing. Cyclicity of matrix trace gives symmetry, and
`trace_conjugate` gives invariance under tangent conjugation. For any
\(k\in G(F_\infty)\), apply the assumed reconstruction to
\(\operatorname{Ad}(k^{-1})Y\) and conjugate by \(k\) to obtain the same
reconstruction with \(Z_i=\operatorname{Ad}(k)X_i\).

## Identifying the Levi component

The real basis \(b_j\) from `leviTangentWeightBasis` diagonalizes
conjugation by a Levi element with eigenvalues \(2^{w_j}\).
Invariance gives
\[
  2^{w_i+w_j}B(b_i,b_j)=B(b_i,b_j),
\]
so a nonzero pairing requires \(w_i+w_j=0\). The zero weight space is the
image of \(L\). On this space the real-valued differential \(D\) agrees
with \(B(LA,\cdot)\) by the hypothesis on the Levi vector \(A\).
Each positive weight basis vector is the velocity at zero of a smooth
curve through the identity in the image of \(U(F_\infty)\). Thus both
\(D\) and the complex-valued differential \(E\) vanish on it by hypothesis.
Since \(LA\) lies in the span of the zero weight vectors, it also pairs
to zero with every positive weight vector. This proves
\(D(b_j)=B(LA,b_j)\) for all \(w_j\ge 0\).

`gradedContraction` finishes the argument by real linear algebra. Put
\(R=\sum_i D(Z_i)Z_i\). Applying \(D\) to the reconstruction and using
the hypothesis \(D(Z_i)=0\) for \(i\in J\) gives
\[
 D(Y)=\sum_i\epsilon_i B(Y,Z_i)D(Z_i)=B(R,Y).
\]
Let \(P\) be the positive weight part of \(W=R-LA\).
On nonnegative weight vectors
both \(W\) and \(P\) pair to zero. On negative weight vectors only the
positive terms of \(W\) can contribute, so \(W-P\) pairs to zero with
the entire basis. Reconstructing \(W-P\) from the \(Z_i\) therefore gives
\(W-P=0\). Since \(E(P)=0\), real linearity of \(E\) now yields
\[
 \sum_i \operatorname{ofReal}(D(Z_i))\,E(Z_i)=E(R)=E(LA).
\]
