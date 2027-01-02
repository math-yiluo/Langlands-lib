# Relative cuspidality and the two elliptic pairings

`RelativeComparison.Statement` derives a version of the second remark
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.4, p. 1163, adapted to the exceptional restriction in
X.3.5, pp. 1165–1166. It concerns the elliptic representatives in a
family \(S\) over a nonarchimedean field of characteristic zero.

Let \(M\) denote the distinguished piece. A relatively cuspidal test
has zero constant term on every listed Levi which does not contain
a conjugate of \(M\). An allowed test belongs to `Twisted.tests` for
the specified orbit parameter and triplet. Write \(L(f,g)\) for
`S.left`, pairing the conjugate of the first constant term with the
second defect, and \(R(f,g)\) for `S.right`, with the roles reversed.
Both include the signed Weyl weights and the given elliptic measures.

Assume the tempered trace, torus separation, interpolation and
elimination statements. Use an admissible character and an expansion
`Elimination.comparison` for every relatively cuspidal second test.
This expansion is in the proper induced traces, with the compatibility,
annihilator expansion and outside trace hypotheses of `Elimination`,
and with Haar probability on the twist torus.

Then \(L+R\) vanishes for arbitrary first test and relatively cuspidal
second test if and only if it vanishes when **both** tests are allowed
and relatively cuspidal. Interpolation can be applied twice by
conjugate symmetry. This avoids assuming the comparison separately on
the cuspidal summand of a Paley–Wiener decomposition.

Now assume `S.probes`, local constancy of all defects, and vanishing
of the elliptic defects at and above \(M\) for allowed tests. Then
the two pairings vanish separately for any relatively cuspidal second
test. Every listed elliptic defect vanishes for such tests. At \(M\)
the defect vanishes for every test. The passage from the elliptic
representatives to arbitrary strongly regular points requires descent.
