# Contraction on a parabolic quotient

`ParabolicContractionStatement` concerns the real tangent space at the
identity of \(G(F_\infty)\), for a smooth affine connected reductive group
over a number field. Fix a parabolic \(Q\) with geometric unipotent radical
\(U\) and smooth rational Levi \(M\). Write \(L\) for the differential of
the inclusion of the Levi into \(G\).

Let \(B\) be `weightedTangentPairing` for a matrix representation, and
suppose a finite family \(X_i\) satisfies
\[
  Y=\sum_i\epsilon_i B(Y,X_i) X_i
\]
with signs negative on \(J\) and positive elsewhere. Put
\(Z_i=\operatorname{Ad}(k)X_i\) for any \(k\in G(F_\infty)\).
Let \(D,E\) be real-linear differentials with values in \(\mathbb R\)
and \(\mathbb C\), respectively. Assume both annihilate velocities at
zero of smooth curves through the identity in the image of \(U(F_\infty)\).
Suppose that \(D(Z_i)=0\) on \(J\), and that some Levi vector \(A\)
satisfies \(D(LY)=B(LA,LY)\) for all Levi vectors \(Y\). Then
\[
  \sum_i D(Z_i) E(Z_i) = E(LA).
\]

This derived identity is useful for pairing the differential of an
Iwasawa height with the differential of a left unipotent-invariant function.
Its origin is the grading in `LeviTangentWeightBasisStatement`. Invariance
of the trace pairing forces weights to pair only with opposite weights.
Consequently the vector dual to \(D\) differs from \(LA\) by positive
weight directions, which \(E\) kills. Vanishing on the distinguished
indices removes the signs.
