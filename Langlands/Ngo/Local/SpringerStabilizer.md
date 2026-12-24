# Geometric stabilizers via the affine Springer action

Let \(k\) be finite and \(K\) algebraically closed and algebraic over \(k\).
Take the split pinned data in good characteristic and the regular
centralizer comparison of `SpringerComparison`. For a disc parameter
\(a\) over \(K\), write \(P\) for the local Picard group on \(K\)-points
and \(M\) for the set of \(K\)-points of the affine Springer fibre.

Suppose a commutative group scheme \(J\) locally of finite type over
\(k\) acts on a \(k\)-scheme \(X\). Assume the geometric component group
of \(J\) is finitely generated. `SpringerStabilizerStatement` requires a
homomorphism \(j:J(\bar k)\to P\) with torsion kernel and a map
\(z:X(\bar k)\to M\) satisfying
\[
  z(gx)=j(g)z(x).
\]
Then every stabilizer scheme over a \(\bar k\)-point of \(X\) is
quasi-compact. The map \(z\) need not be injective or surjective.

This consequence of the freeness argument in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 3.4.1, printed p. 43, uses
`SpringerFreeStatement` for the action on the whole affine Springer fibre.
It therefore works without a generic regular semisimplicity assumption.
The torsion assertion for the point stabilizers passes back through \(j\).
A torsion-free component lattice acts freely, so `LatticeStabilizerStatement`
gives the scheme condition used in `SpringerLatticeDescentStatement`.
Constructing the comparison maps is a separate geometric problem.
