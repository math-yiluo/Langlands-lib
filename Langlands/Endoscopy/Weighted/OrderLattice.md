# Common translations from valuations and norms

Let \(R,R'\) be commutative groups with homomorphisms \(v,w\) into a
finitely generated torsion-free abelian group \(A\). Write \(V=v(R)\)
and
\[
  m = |(A/V)_{\mathrm{tors}}|.
\]
This is a positive integer since the torsion submodule of a finitely
generated abelian group is finite. The intended \(A\) is the integer
dual of the rational character group of a torus. Then \(v,w\) record
orders of character values at base and extension points.

Suppose \(i:R\to R'\) satisfies \(w i=v\). Assume that
\(n\,w(R')\subseteq V\) for a positive integer \(n\) coprime to \(m\).
For example, this inclusion follows from a norm \(N:R'\to R\)
satisfying \(v(Nx)=n\,w(x)\). For \(y\in w(R')\), its class in \(A/V\)
is killed by \(n\), so lies in the torsion subgroup. Its order divides
both \(n\) and \(m\), hence equals one. This is `mem_of_nsmul_mem`.
Consequently \(w(R')=V\).

Since \(V\) is finitely generated and torsion free over \(\mathbb Z\),
it is free. Projectivity gives a linear section of \(v:R\to V\) in
additive notation. Write \(s:V\to R\) for the corresponding
multiplicative homomorphism `sectionHom`. Then \(s\) and \(i s\)
are sections of the two valuation maps onto the same group \(V\).

`TranslationLattice.ofValuation` and `TranslationLattice.ofNorm` transport
these sections by specified isomorphisms with stabilizers, under which
the chosen subgroups correspond to the kernels. Each section meets
the kernel trivially. For the covering property, if \(s'\) is a
section and \(x\) has valuation \(l\), then \(s'(l)^{-1}x\) lies in
the kernel. This proves both complement properties and keeps the upper
translation map equal in coordinates to the extension of the lower one.
