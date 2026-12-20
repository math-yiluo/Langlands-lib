# Rational torsor characters and traces on lattice quotients

`Langlands.Ngo.Counting.RationalLatticeTraceStatement` gives a rational
groupoid formulation of Proposition 8.1.13 and the formula following it
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.9–13,
pp. 138–140.

Let a commutative group scheme \(G\) act on \(X\), both locally of
finite type over a finite field \(k\). Assume quasi-compact geometric
stabilizers and a finitely generated geometric component group \(B\).
Write \(P=G(\bar k)\), \(c:P\to B\) for the projection and \(\sigma\)
for geometric Frobenius. Start with a discrete subgroup scheme \(L\)
whose geometric points are torsion-free, stable under \(\sigma\) and
have finite-index image in \(B\). Assume that the fppf orbit quotient
\(X/L\) is represented by a finite type scheme \(Y\).

The rational groupoid of torsors with equivariant map to \(X\) is finite
up to isomorphism with finite automorphism groups. It has a class weight
\(\mathrm{cl}\) in the finite continuous cohomology group \(H^1(k,P)\),
computed by the cocycle of any geometric section. For any field \(K\)
of characteristic zero, every character \(\kappa:H^1(k,P)\to K^\times\)
has a finite-order component lift \(\chi:B\to K^\times\).
Thus \(\psi=\chi\circ c\) is Frobenius invariant and
\(\psi(z(\sigma))=\kappa([z])\) for every continuous cocycle \(z\).

For **each** such lift, \(L(\bar k)\cap\ker\psi\) is realized by a
finite-index refinement \(L'\) with both quotients of finite type.
The map \(X/L'\to Y\) is finite étale surjective and preserves
separatedness over \(k\) when passing from \(Y\) to \(X/L'\).
There is a sequence \(t\) with
\[
t(1)=\#G^0(k)\sum_{[A]}
  \frac{\kappa(\mathrm{cl}(A))}{\#\operatorname{Aut}(A)} .
\]
For each finite extension \(E/k\), `IsExtensionMass` for \(\psi\)
holds precisely for \(t([E:k])\). This uses rational objects over
\(E\), with the weight evaluated on the geometric Frobenius of \(E\)
and normalization by \(\#G^0(E)\). The assertion leaves \(t(0)\) free.

`HasRationalLatticeTraces` applies to **any** represented finite type
group and orbit quotients \(q:G\to Q,\ \pi:X\to Z\) by a discrete
subgroup killed by \(\psi\). Fix \(\ell\) invertible in \(k\) and a
field isomorphism \(e:\overline{\mathbf Q}_\ell\to K\).
For separated \(Z\) there is a descended action and an invariant
component character \(\xi\) of \(Q\) with
\(e(\xi([q(g)]))=\psi(g)\). On the simultaneous \(\xi\)-eigenspaces
for translation pullbacks in \(H_c^i(Z_{\bar k},\overline{\mathbf Q}_\ell)\)
geometric Frobenius restricts to automorphisms \(F_i\) satisfying
\[
 t(n)=e\left(\sum_i(-1)^i\operatorname{Tr}(F_i^n)\right)
 \qquad(n>0).
\]
For arbitrary finite type \(Z\) the same assertion uses a supplied
`CompactExtension` satisfying `AgreesOnSeparated` and `HasLocalization`.
Its existence is a separate question.

This formulation combines the character comparison in `PointCharacter`,
the section description in `QuotientTwists` and the refinement in
`LatticeChoice`. The common sequence comes from geometric twist masses
via `ExtensionMass`, `DegreeLattice` and `FiniteTypeLattice`.
