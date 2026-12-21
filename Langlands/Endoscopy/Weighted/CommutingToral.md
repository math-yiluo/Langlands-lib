# Commuting vectors in a regular adjoint characteristic fibre

The predicate `ToralCentralizer G x` means that a maximal torus represents
the full centralizer of the Lie element \(x\). Both properties persist
under field extension by `maximalTorusBaseChange` and
`elementCentralizer_isRepresentedBy_baseChange`.

This module gives the algebraic separation condition for the lattice
criterion of `CommutingPerturbation`. Let \(G\) be smooth, affine and
connected over a field \(k\). Suppose \(x\) has toral centralizer after
extension to an algebraically closed field \(K\). Let \(\rho\) be a
representation with injective differential. The theorem `commuting_zero`
proves that \(z=0\) if

* \(y\) has the same adjoint characteristic polynomial as \(x\),
* \(d\rho(z)\) has the same characteristic polynomial as the zero matrix,
* \([y,z]=0\).

The proof extends the centralizer dimension argument in
`Ngo.RegularSemisimple.finrank_le`. Work first over an algebraically
closed field. The element \(x\) lies in the Lie algebra of its torus
centralizer \(T\) and is semisimple. The Lie centralizer of the semisimple
part of \(y\) has dimension at most \(\dim T\) by the characteristic
polynomial comparison. A maximal torus containing that semisimple part
in its Lie algebra gives the opposite bound by conjugacy of maximal tori.
Hence the Lie centralizer is exactly the Lie algebra of this latter
torus. It contains \(z\) because the Lie centralizer of \(y\) is contained
in that of its semisimple part. This proves `commuting_semisimple`.

The bracket and the adjoint characteristic polynomial commute with field
extension. Thus the preceding argument applies over \(K\).
Cayley–Hamilton makes \(d\rho(z)\) nilpotent over \(k\). Over \(K\) it
is also geometrically semisimple, hence zero. Injectivity of the field
map and of the original differential finishes the proof. The use of
\(\rho\) here accounts for the central directions annihilated by the
adjoint differential.
