# Counting hypotheses from a Springer lattice

`SpringerCountingQuotientStatement` relates Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 3.4.1 (p. 43), to the hypotheses
for counting in §8.1.9 (p. 138). It is a derived implication for a
specified finite-field model.

Let \(k\) be finite and \(K=\bar k\). Use the split pinned data in good
characteristic, a regular centralizer comparison and a generically regular
semisimple disc parameter over \(K\). Choose a presentation of the local
Picard functor by finite type stages and a projective presentation of the
Springer fibre with reduction \(R\). Let the finitely generated torsion-free
abelian group \(\Lambda\) lift the maximal free component quotient of the
local Picard group via \(l\).

Take an ind-projective presentation over \(k\) with reduction \(U\), an
action \(\alpha\) on \(U\) of a locally finite type commutative \(k\)-group
scheme \(J\), and an isomorphism \(U_K\simeq R\). Write \(z\) for the map
from \(U(K)\) to the affine Springer points induced by this isomorphism
and the reduction. Suppose \(r:\Lambda\to J(K)\) has torsion-free,
Frobenius-stable image projecting to a subgroup of finite index in
\(\pi_0(J_K)\). Require
\[
 z(r(i)x)=l(i)z(x)
\]
for each lattice element \(i\) and geometric point \(x\).

Then \(\pi_0(J_K)\) is finitely generated, geometric stabilizers are
quasi-compact, and `HasFiniteTypeLatticeQuotients` holds. The latter
requires both the group quotient and the orbit quotient by the same
discrete subgroup to be represented over \(k\) and of finite type.

The lattice criterion converts geometric freeness into quasi-compactness.
`DiscreteLatticeStatement` realizes the subgroup, `LatticeGroupExistenceStatement`
gives the group quotient, and `SpringerLatticeDescentStatement` applies
to the orbit relation transported by \(z\). This does not assert that an
arbitrary lift of the free component quotient is Frobenius-stable.
