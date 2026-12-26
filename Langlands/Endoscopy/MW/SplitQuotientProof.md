# Proof of the determinant formula on the real split quotient

`Langlands.Endoscopy.MW.splitQuotient` proves `SplitQuotientStatement`
by comparing the operator of MW I.3.3 (2) with the operator on the
lattice in `CenterQuotient`.

Evaluation of an invariant real cocharacter is constant on each orbit
of simple roots. To realize prescribed values on the omitted orbits,
assign zero on the Levi simple roots. Linear independence and the
divisibility of the additive group of real numbers allow extension to
an integral linear form with real values on the character lattice.
Extend the domain to the rational character space and average over
\(\Gamma\). This leaves the simple values unchanged, proving surjectivity.
The kernel is the space annihilating all the simple roots, namely
\(\mathcal A_G\).

Write \(u\) for evaluation. The twist acts by precomposition with the
inverse on characters, so \(u(\theta v)=u(v)\circ\sigma^{-1}\). If
\(u(v)=u(\theta v)\), the same extension argument works for the finite
action of \(\Gamma\times\langle\theta\rangle\). This gives a fixed
cocharacter with the same tuple as \(v\). Consequently
\[
 \ker(u\circ(1-\theta))=\mathcal A_{\widetilde M}+\mathcal A_G.
\]

On the orbit lattice \(X\), the difference \(d\) from `CenterQuotient`
acts on coefficients as \(b\mapsto b-b\circ\sigma\). Since a permutation
and its inverse have the same cycle type, there is a permutation
\(c\) with \(\sigma c=c\sigma^{-1}\). Taking the coefficients of a real
tensor and precomposing by \(c\) gives coordinates in which the operator
acts as \(b\mapsto b-b\circ\sigma^{-1}\).

Apply the inverse coordinates after \(u\), then the real extension of
\(d:X\to dX\). The resulting map onto \(\mathbb R\otimes_{\mathbb Z}dX\)
has the kernel displayed above, because the inclusion of \(dX\) remains
injective by flatness. The first isomorphism theorem now identifies the
quotient with this real tensor space and carries the induced difference
to the scalar extension of \(d|_{dX}\). Invariance of determinant under
conjugation and `centerQuotient` give the stated order.
