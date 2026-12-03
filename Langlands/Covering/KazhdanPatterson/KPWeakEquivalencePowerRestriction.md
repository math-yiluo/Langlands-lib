# Weak equivalence from an intertwiner on the determinant-power subgroup

Let \(f\) be a nonzero intertwiner between the restrictions of two
complex representations \(\rho\) and \(\sigma\) to \(N\). Every element
of \(N\) fixes \(f\) under the action \(g \cdot f = \sigma(g) f \rho(g)^{-1}\).
When \(N\) is normal and has finite index, the orbit of \(f\) spans a
nonzero finite-dimensional representation on which \(N\) acts trivially.
If \(G/N\) is abelian, the commuting operators on this span have a
common eigenvector. Its eigencharacter \(\lambda\) is trivial on \(N\),
and the eigenvector intertwines \(\rho\) with the \(\lambda^{-1}\)-twist
of \(\sigma\).

`isKPWeaklyEquivalent_of_powerRestrictionIntertwining` applies `Clifford.exists_twist_intertwining_of_finiteIndex` over a nonarchimedean local field \(F\) with \(n \ne 0\) in
\(F\) and \(r > 0\). It takes a continuous surjective projection \(p\)
to \(\mathrm{GL}_r(F)\) that kills the coefficient inclusion. For two
irreducible smooth representations genuine for the same faithful
coefficient character, the input is a nonzero map from \(\pi'\) to
\(\pi\) intertwining on \(p^{-1}\bigl(\det^{-1}((F^\times)^n)\bigr)\).
The local-field and exponent hypotheses give finite index and
smoothness of the resulting twist. The quotient character descends
through \(\det \circ p\) to a character \(\chi\) of \(F^\times\) trivial
on \(n\)-th powers. Irreducibility makes the resulting nonzero map
from \(\pi'\) to the \((\chi \circ \det \circ p)\)-twist of \(\pi\)
an isomorphism, witnessing weak equivalence.

The representation-theoretic origin is the abelian-quotient
decomposition in the proof of Kaplan–Lapid–Zou Lemma 3.4 and the
determinant-twist convention in Definition 4.2.
[Journal article](https://doi.org/10.1090/ert/659)
