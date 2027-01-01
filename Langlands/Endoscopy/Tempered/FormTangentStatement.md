# Matrix images for a bilinear isometry group and its Lie algebra

Let \(K/F\) be a field extension in characteristic zero and \(J\) an
invertible matrix over \(F\) with a finite index set. Let \(G\) be
`FormIsometry.groupScheme J sl`, where the proposition `sl` specifies
whether to impose determinant one. Write \(\rho\) for the inclusion,
\(\sigma\) for its base change to \(K\), and \(D=J_K\).

`Langlands.Endoscopy.Tempered.FormTangentStatement` asserts that both
inclusions are monomorphisms on the underlying schemes over their bases.
The matrix image of \(G_K(K)\) under \(\sigma\) consists of exactly the
invertible \(Q\) satisfying
\[
 Q^t DQ=D,\qquad \texttt{sl}\ \Longrightarrow\ \det Q=1 .
\]
The image of \(d\sigma\) on the Lie kernel over \(K\) consists of exactly
the matrices \(Y\) with \(Y^tD+DY=0\). The corresponding assertion holds
for \(d\rho\) over \(F\) with \(J\) in place of \(D\). For every rational
tangent vector \(x\), the matrix of its scalar extension is the entrywise
extension of \(d\rho(x)\).

This is a matrix calculation for comparing stable Lie classes with
invariant fibers in the regular orbital integrals used in the character
expansion of AGIKMS, Appendix D.4, pp. 188–189. The determinant condition
distinguishes the conjugating groups even when their Lie images agree.
