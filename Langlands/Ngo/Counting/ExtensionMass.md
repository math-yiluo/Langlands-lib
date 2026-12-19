# Rational quotient counts over a finite extension

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.2–3,
pp. 136–137, describes quotient objects by twists. On p. 140, just
before Corollary 8.1.14, the same character is used over all finite
extensions. `ExtensionMassStatement` states the comparison of these
descriptions for an action on a scheme.

Let \(G\) be commutative and act on \(X\) over the finite field \(k\),
with both schemes locally of finite type. For a finite extension \(E/k\)
let \(a_E\) be the pulled-back action on \(X_E\). The rational groupoid
consists of fppf sheaf torsors for \(G_E\) with equivariant map to \(X_E\).
For a geometric section \(x\) of the torsor of \(A\), let \(p_x\) be
the unique element taking \(\sigma_E(x)\) to \(x\), where \(\sigma_E\)
is geometric Frobenius. An isomorphism \(s:\bar E\to\bar k\) over \(k\)
sends this element to \(p_{x,s}\in G(\bar k)\) via the projection
\(G_E\to G\).

For a character \(\chi:G(\bar k)\to K^\times\), `IsExtensionMass`
requires finiteness of the rational groupoid, existence of a geometric
section for each object and an arrow-invariant weight \(w\) with
\(w(A)=\chi(p_{x,s})\) for **every** \(x,s\). Its scalar is
\[
 m=\#G^0(E)\sum_{[A]}\frac{w(A)}{\#\operatorname{Aut}(A)}.
\]

Assume quasi-compact geometric stabilizers, \(K\) of characteristic
zero and \(\chi\) invariant under geometric Frobenius over \(k\).
Write \(n=[E:k]\). If `DegreeTwists` is finite in degree \(n\), then
`IsExtensionMass` holds precisely for \(m=\mathtt{degreeMass}(n)\).
The latter expression uses \(\sigma_k^n\) on geometric points and the
order of its fixed subgroup in the neutral kernel.

The comparison combines the change of field in `DegreeTwistsStatement`,
the torsor description in `QuotientTwistsStatement` and the neutral order
in `DegreeNeutralStatement`. A change of section modifies the label by
a Frobenius coboundary. Changes of \(s\) act by Galois automorphisms,
which on each individual point act as powers of Frobenius since the point
is defined over a finite extension. This file gives the statement only.
