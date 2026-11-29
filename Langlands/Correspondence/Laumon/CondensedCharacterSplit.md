# Character image adjoints on split covers

Let \(\Lambda\) be a commutative condensed ring, \(\pi\colon T\to X\) a
weakly étale map of schemes, and \(G\) a finite commutative additive
group acting on \(T\) by automorphisms \(\sigma_a\) over \(X\). Assume
that the order of \(G\) is a unit in the global sections of
\(\Lambda\), and that the self-pullback \(T\times_X T\) is the
coproduct, indexed by \(a\in G\), of copies of \(T\) embedded by
\((\sigma_a,\mathrm{id})\). Let \(\chi\) be an additive character of
\(G\) with values in the global sections of \(\Lambda\).

Under these hypotheses `isIso_character_coverAdjoint` states that the
adjoint of the inclusion of the image of the averaging projector for
\(\chi\) is an isomorphism: the map from the pullback of the image to
\(T\) to the regular \(\Lambda\)-module on \(T\) is invertible.

Evaluation along the identity of \(T\) is pullback of the image
inclusion followed by the adjunction counit, since the identity deck
map acts as the identity on coefficients. The imported theorem
`condensedCharacterImage_rootEvaluation_isIso`, which has the same
hypotheses, gives invertibility of this evaluation.
