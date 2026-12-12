# Cancellation on the compact Cartan

`HasVanishingCompactCartanSum` records that two functions on the zero group sum
to zero on the regular points of a specified compact Cartan.
`hasVanishingCompactCartanSum_of_single_root_flip` proves this when the ambient
group is connected and both functions have the compact-Cartan character formula
at the same parameter, with positive systems \(S\cup\{\alpha\}\) and
\(S\cup\{-\alpha\}\).

Write a regular Cartan element as \(b=\exp X\). The chamber change subtracts
\(\alpha\) from the half sum of positive roots, so each Weyl numerator term
acquires a factor of \(e^{\alpha(X)}\). The adjoint action of \(b\) on each
root space determines the corresponding denominator factor. The factors
indexed by \(S\) agree, and
\(1-e^{\alpha(X)}=-e^{\alpha(X)}(1-e^{-\alpha(X)})\).
Regularity makes each denominator factor nonzero. The two formulas thus
have opposite values at \(b\).

This is the cancellation of the two compact-Cartan formulas in Wilfried
Schmid, *Two Character Identities for Semisimple Lie Groups*, Lecture Notes in
Mathematics 587 (1977), Lemma (64) and formula (65), p. 216.
