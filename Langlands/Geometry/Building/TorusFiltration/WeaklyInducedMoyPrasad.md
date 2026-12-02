# Moy–Prasad comparison for weakly induced tori

Let \(F\) be a nonarchimedean local field, \(K=F^{\mathrm{ur}}\),
and \(T/K\) a weakly induced torus. At \(0<r\le s\le 2r\),
`minimalCongruentMoyPrasadOfWeaklyInduced` compares its minimal
congruent point quotient with the additive quotient of the
actual Lie lattices. The construction includes the trivial
quotients at equal depths and applies in mixed and equal characteristic.
The filtration API uses affineness of \(T\), which follows for any torus
from `SplittingAssembly.isAffine_of_isTorus`.

Choose a factorization through an induced torus \(U\) of the
\(d\)-th power, with \(d\) prime to the residue characteristic.
`WeaklyInducedFactorization.moyPrasadAddEquiv` maps the point class
to \(U\), applies the induced comparison, transfers the Lie class
back, then multiplies by the inverse of the degree unit in the
valuation ring of \(K\). Naturality on the endomorphism of \(U\)
obtained by composing the transfer and inclusion gives the square
with the inclusion on both quotients. The degree acts as a unit on the
Lie quotient and injectively on the point quotient. These facts give
bijectivity by `KPTorusTransfer.transfer_bijective`.

For a map \(T\to T'\) with any two factorizations, compose the
transfer out of \(U\), the given map, and the inclusion into the
induced torus for \(T'\). Apply induced naturality there and
cancel the source degree, then use injectivity on the Lie side
of the target inclusion. This proves naturality of the transferred
comparison, expressed by `minimalCongruentMoyPrasadOfWeaklyInduced_natural`.
Applying naturality to the identity proves
`minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization`.

The construction realizes the weakly induced case of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition B.6.9,
printed pp. 673–675 (PDF pp. 704–706), on the quotients of
Corollary B.10.13, printed pp. 691–692 (PDF pp. 722–723).
The Lean proof uses the restriction and norm factorization of
Proposition B.6.6, printed pp. 671–672 (PDF pp. 702–703).
Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
