# Averaging tests in a local character expansion

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Remark 1.6.2(3), pp. 22–23, compares the full even
orthogonal packet on the identity component with the connected packet
on invariant tests. `OuterExpansionStatement` is an auxiliary calculation
for using this averaging in the regular coefficient argument of §D.3
(pp. 183–188).

Let \(A\) be a local expansion for a family of admissible irreducible
representations of \(G\), as in `Tempered.Expands`. Write \(c\) for a
topological group automorphism and \(\tau\) for a complex linear operator
on the Lie algebra test space. `OuterCompatible` requires the following
three properties.

* For each Lie algebra test \(x\) and all sufficiently large \(n\),
  \(A_n(\tau x)=A_n(x)\circ c^{-1}\), where \(A_n\) is the group chart.
* The Fourier transform in \(A\) commutes with \(\tau\).
* Every regular orbital distribution in \(A\) is invariant under \(\tau\).

Then `averagedExpansion` gives an expansion of the same family with chart
\(\tfrac12(A_n(x)+A_n(x)\circ c^{-1})\), unchanged regular distributions,
and lower distributions \(D\) replaced by \(\tfrac12(D+D\circ\tau)\).
All coefficients, exponents and radii remain unchanged. If \(c\) is
involutive, the group test average is idempotent.

For even orthogonal groups the intended \(c\) is conjugation by a
representative of the outer involution. The statement leaves compatibility,
in particular the invariance of the chosen regular distributions, as an
explicit hypothesis. It does not assume the individual representations
are invariant under the automorphism.
