# Recovering the residual integral

The change of parabolic in AGIKMS v3, Theorem 1.8.1(1) and Lemma 2.1.8,
leads to a residual representative \(w\varepsilon^{-1}\). This module
derives the change of variables for its unnormalized integral in the
direction starting from a same-Levi integral. All parabolics are in the
ambient locally compact nonarchimedean group, which may be disconnected.

For a lift \(w:D\to E\), `Lift.realizes_normalizedOperator_one` assumes
the ordered entry for \(D,w^{-1}Ew\) realizes the same-Levi integral.
The operator `normalizedOperator` with scalar one then realizes the Weyl
integral for the pushforward measure under conjugation by \(w\).
The proof uses the same-Levi integral evaluated at \(w^{-1}g\) and changes
variables by the quotient homeomorphism. At a representative \(y\) in
the radical of \(E\) the inverse change uses \(w^{-1}yw\). Transport of
the smooth weak integral gives absolute convergence on every smooth dual
test together with the representing vector.

For a conjugator \(\varepsilon:D\to F\), `Conjugator.untranslate` sends
an operator with source \(I_D(\pi)\) and target \(I_E(w\pi)\) to one
with source \(I_F(\varepsilon\pi)\) and target
\(I_E((w\varepsilon^{-1})(\varepsilon\pi))\). It precomposes by inverse
left translation and applies the inverse alignment on the target.
`translate_untranslate` recovers the original operator by cancellation
of both equivalences. `realizes_untranslate` pulls the Weyl integral back
along the quotient identification that fixes representatives in the
target radical. Transport of the smooth dual tests uses the equivalence
of the two Levis. Both quotient comparisons assume the indicated measures
match and the quotient measurable structures are Borel.

These arguments work at any point of convergence of the original entry.
Restriction of the residual integral to a subgroup and comparison of the
normalizing factors are separate issues.
