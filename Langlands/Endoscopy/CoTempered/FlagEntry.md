# Measures for a step in a flag path

This is an auxiliary calculation for the two products of normalized intertwining operators in AGIKMS, Theorem 6.5.1, p. 114. It uses the quotient convention of `GenericIntertwining` and the normalization of `SameLeviFamily.normalize`.

Let \(a\) be the preceding product of lifts and \(c\) the next lift. In the original Levi coordinates the two parabolics are the pullbacks by \(a\) and \(ca\). Conjugation by \(a\) takes their radicals to the radical at the intermediate vertex and the radical pulled back by \(c\). It also carries their intersection to the corresponding intersection. This gives the homeomorphism `stepChart` of left quotients. Composing with the Weyl quotient chart for \(c\) gives `stepWeyl`. On representatives the result is conjugation by \(ca\).

`realizesAlong` uses change of variables on the quotient and `LeviParabolic.Realizes.conj` to transport the integral. `normalizeAlong` moves the reciprocal normalization through the linear translation. Its argument is the pair of pullbacks in the original coordinates.

`entryAtSource` and `entryAtStep` construct initial comparisons for the first and subsequent arrows. Each uses the raw integral on its own initial chamber, equality of the Weyl measure with the indicated pushforward, and the factorization of the scalar into the left factor times the reciprocal normalization. These local measure and scalar equalities are hypotheses. The proofs do not divide by a continued operator or specialize either scalar at a singular point.
