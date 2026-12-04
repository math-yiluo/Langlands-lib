# Agreement on weakly induced tori

`minimalCongruentMoyPrasadAgreement` proves
`MinimalCongruentMoyPrasadAgreementStatement`. The integer-shift map
of Kaletha–Prasad Proposition B.10.16 agrees with the functorial
weakly induced isomorphism of Proposition B.6.9 on their common range
`1 ≤ r ≤ s ≤ r + ⌊r⌋`, including integral `r` and `r = s`. Both maps
act on the same minimal congruent point and Lie quotients.

`minimalCongruentMoyPrasad_eq_ofInduced` treats an induced torus and
`minimalCongruentMoyPrasad_eq_ofWeaklyInduced` a weakly induced one. The
depth bound `s ≤ 2r`, introduced by a `let` in the statement, is passed to
the latter.

The fixed Weil calculation transports to an arbitrary induced torus by
`minimalCongruentMoyPrasadFunctoriality` and the point and Lie quotient
equivalences from its Weil presentation. For a weakly induced torus,
choose a prime-to-residue-characteristic factorization through an induced
torus. Naturality of the integer-shift map and the weakly induced
comparison's square for this factorization identify both images in the
induced Lie quotient. Composing the inclusion with transfer acts by an
invertible degree, so the inclusion on Lie quotients is injective and
the classes agree. Independence of the factorization identifies the
result with the chosen weakly induced comparison.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.10.16, printed pp. 694–695, and Proposition B.6.9, printed pp. 673–675,
give the two comparisons and reduce their agreement to the induced
case. Corollary B.10.13 identifies the minimal congruent and standard
filtrations in the weakly induced case.
