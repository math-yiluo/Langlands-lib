# Conjugation along powers and compact perturbations

In a topological group, `ContractsBy x u` means that
\(x^{-n}u x^n\) converges to the identity as \(n\) tends to infinity.
The direction of conjugation is the one used for central elements in
`ChamberSystem.contracts`. These lemmas allow comparison of a central
point with a cocharacter value when their powers differ by compact factors.

For a compact set \(K\) and a neighborhood \(U\) of the identity, there
is a neighborhood \(V\) of the identity such that \(g^{-1} V g\subset U\)
for every \(g\in K\). The proof applies the tube lemma to the inverse
image of an open neighborhood inside \(U\) under conjugation, using the
compact set \(\{1\}\times K\).

* `ContractsBy.pow_iff` shows that taking a positive power \(x^k\) gives
an equivalent test. One implication follows by passing to the subsequence
of multiples of \(k\). For the converse write \(n=kq+r\) with \(r<k\).
The finite set of powers \(x^r\) is compact, so the uniform neighborhood
above works for every remainder as \(q\) tends to infinity.
* `ContractsBy.mul` shows that multiplying \(x\) by a commuting element
\(z\) with powers in a compact set preserves contraction. Indeed, the
new sequence is obtained from the old one by conjugation by \(z^{-n}\).
If \(z\) belongs to a compact subgroup, applying the same argument to
\(z^{-1}\) gives the converse in `ContractsBy.mul_iff`.
