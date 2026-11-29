# Root evaluation of a condensed Kummer line

Let \(Y\) be a scheme, \(n>0\) an integer, and \(f\), \(\zeta\) global
functions on \(Y\) with \(\zeta^n=1\). Translation of the tautological
root by powers of \(\zeta\) defines the cyclic action
`kummerCoverAction` of \(\mathbf Z/n\) on the root scheme of \(f\) by
automorphisms over \(Y\). This needs no further hypothesis.

For the remaining statements assume that \(Y\) is connected, that
\(n\) and \(f\) are units in \(\Gamma(Y,\mathcal O_Y)\), and that
\(\zeta\) is a primitive \(n\)-th root of unity at a given point of
\(Y\) with values in a separably closed field. The root scheme is then
a finite étale torsor under \(\mathbf Z/n\). The pullback of the cover
along itself is a finite coproduct of translated sheets
(`kummerCover_split`): the torsor splitting gives this coproduct, with
its indexing transported from the lifted cyclic group to `ZMod n`. The
torsor action on geometric fibres also gives transitivity between
points over the same base point (`kummerCover_exists_translation`).

Under the same hypotheses, for a prime \(\ell\) and a character
\(\chi\) of \(\mathbf Z/n\) with values in the algebraic closure of
\(\mathbf Q_\ell\), `condensedKummerLine_coverAdjoint_isIso` states
that the adjoint of the inclusion of the Kummer character image is an
isomorphism on the root cover. The order \(n\) is a unit in the
coefficient ring, so the generic character-image evaluation theorem
`isIso_character_coverAdjoint` applies to the coproduct above. At the
diagonal sheet, evaluation is the adjoint of the Kummer image
inclusion. Its invertibility expresses the trivialization of the
character line on the root cover, as in Laumon 1987,
Remarque (1.1.3.7), p. 140, where the function is a map to
\(\mathbf G_m\).
