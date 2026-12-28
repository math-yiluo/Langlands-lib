# Noncentral rational descent with independent orbit choices

`SelectedRationalReductionStatement` is a sufficient criterion for the
noncentral case of Arthur, *A stable trace formula II. Global descent
formulas*, §2, Corollary 2.2(a), pp. 25–26, (2.8). It isolates the use
of Theorem 1.1(a), (1.8), in the reduction. It uses the invariant
projection and elliptic recursion of *A stable trace formula I. General
expansions and coefficients*, §§2 and 7.

Fix \(q:G\to Q\) with the given central kernel over a number field.
Assume `DescendantLevelsStatement`, `UnipotentRawProjectionStatement`,
`InvariantLeviTransportStatement` and `DescendantDimensionStatement`.
For all sufficiently large finite place sets \(S\), the assertion is
uniform in the subsequent data. The test settings, bases, coefficient
system, its solution \(W\) and raw families are explicit. The two
changes of setting are `ZExtensionReduction` and `CharacterReduction`
for an extension \(H\to G\), its preimage central data and the setting
on \(H\) with trivial central data.

Use the strict part of the induction on II, p. 15, for the cases of
\(W\) with smaller derived dimension than \(G\). If \(G\) is
non-quasi-split, assume preservation of derived dimension along the
extension, the Levi trace system and `ProjectionData`. These include
the expansion and trace identities, coverage of auxiliary cases,
interpolation on exceptional test pairs, invariant periods and local
variation. On a non-quasi-split \(H\) with simply connected derived
group the further input is measured (1.8) at admissible noncentral
extended elliptic labels with trivial central data.

Consider a noncentral extended elliptic label \(a\) on \(G\) with
`RationalOrbitData`. This includes admissibility, central projection
for nonunipotent elliptic labels over its semisimple part, and one
compatible slice at each class admitting a bounded lift. Write \(c\)
for that semisimple part. For each such rational class \(d\) over
\(c\), select an endoscopic unipotent orbit sum using **any** lift,
slice with `ComparisonInputs` and Jordan coordinate as in
`OrbitSelection`. Its divisor is
\(\lvert Q_{d,+}(F)/Q_d(F)\rvert\), with \(Q_d\) the connected
centralizer. Let \(g(d)\) be the result.

There is exactly one such function extended by zero at classes with no
bounded lift. Even allowing arbitrary values there, every selection has
finite weighted support and satisfies
\[
 a_{\rm ell}^{G,\mathcal E}(a)
   = \sum_d i^G(S,d)\,g(d).
\]
The weight uses the image levels of the raw family and any rational
representatives. The assertion includes an empty fibre. Construction
of the analytic inputs and proof of (1.8) on the extension remain
separate from this implication.
