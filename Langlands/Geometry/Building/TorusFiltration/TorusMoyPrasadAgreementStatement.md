# Agreement of the two minimal congruent torus comparisons

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its
maximal unramified extension, and `T` a weakly induced `K`-torus.
`MinimalCongruentMoyPrasadAgreementStatement` states that for
\(1\le r\le s\le r+\lfloor r\rfloor\), the integer-shift homomorphism
`minimalCongruentMoyPrasad` equals the underlying homomorphism of
`minimalCongruentMoyPrasadOfWeaklyInduced`. Both maps go from the minimal
congruent point quotient `minimalCongruentQuotient` to the additive group
of the minimal congruent Lie quotient `minimalCongruentLieQuotient`,
written multiplicatively in Lean.

The integer-shift map takes `h𝔩` for the Lie-lattice congruence of
Lemma A.5.13(4) and `hF` for the congruence–Lie functoriality of
Proposition A.5.19(3). The weakly induced map applies because `1 ≤ r`
gives `0 < r` and `⌊r⌋ ≤ r` gives `s ≤ 2r`. The equal-depth case is
included, with both quotients trivial.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered
as `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The agreement is in Proposition B.10.16, printed pp. 694–695 (PDF
pp. 725–726). The weakly induced comparison comes from Proposition
B.6.9, printed pp. 673–675 (PDF pp. 704–706), with Corollary B.10.13,
printed p. 692 (PDF p. 723), identifying the standard and minimal
congruent filtrations in this case.
