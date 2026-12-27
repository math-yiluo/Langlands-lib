# The norm plane behind one symmetric-root sign

`Langlands.Endoscopy.Tempered.SymmetricRootPlaneStatement` connects the two uses of the quadratic sign in AGIKMS, Appendix D, proof of Lemma D.3.1 (p. 187). The first comes from changing the splitting, the second from rescaling the quadratic form on a root plane.

Let \(K/F\) be Galois with \(F\) a nonarchimedean local field of characteristic zero. Consider a finite Galois-stable root set in an additive lattice with a-data \(A\) and a symmetric root \(\alpha\). The fixed field \(E\) of the stabilizer of \(\{\alpha,-\alpha\}\) is finite over \(F\). Give it the spectral local field structure. Then \(d=A(\alpha)^2\) is a nonsquare unit of \(E\), where unit means a nonzero field element.

For any \(b\) in `pmRootFieldUnits` let \(t\) denote the corresponding unit of \(E\). The root norm condition `IsRootNorm` for \(b\) is equivalent to

\[
 \exists x,y\in E,\qquad x^2-dy^2=t.
\]

Hence the sign which is +1 for a root norm and −1 otherwise equals the Hilbert symbol \((d,t)_E\). For every unitary additive character of \(E\), the canonical norm-plane character and the one obtained by scaling the additive character by \(t\) satisfy `RootRescaling` with precisely this sign. Identifying global root-space coordinates with these planes is a separate step.
