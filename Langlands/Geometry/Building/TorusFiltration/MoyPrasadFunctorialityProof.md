# Functoriality of the integer-shift torus Moy–Prasad homomorphism

`minimalCongruentMoyPrasadFunctoriality` proves
`MinimalCongruentMoyPrasadFunctorialStatement` in every universe `u`.
For a homomorphism \(f\colon T\to U\) of tori over the maximal
unramified extension \(K\) of a nonarchimedean local field, its
differential preserves the Lie filtration at every depth. The
constructed Moy–Prasad homomorphisms commute with the maps induced by
\(f\) on point quotients and by its differential on Lie quotients
for \(1\le r\le s\le r+\lfloor r\rfloor\). This includes \(r=s\).

The first clause is `map_minimalCongruentLie_le`, which extends \(f\)
to the smooth models at each depth and applies their differential.
For the quotient square, put \(n=\lfloor r\rfloor\) and \(r_0=r-n\).
The point filtration is preserved by \(f\), so Corollary 2.10.10
extends it to a homomorphism of the smooth models at \(r_0\). The
identifications of their level-\(n\) congruence subgroups with
\(T(K)_r\) and \(U(K)_r\) respect the maps on points because
both maps act by \(f\) on generic points.

Given the Lie-lattice formula `h𝔩`, the Lie projections from the
model quotients at levels \(n,2n\) to the Lie quotients at depths
\(r,s\) preserve the generic Lie representatives. On such
representatives the differential commutes with these projections,
since both composites send \(X\) to the class of \(df(X)\).
The proof evaluates the supplied model congruence–Lie square `hF`
on a representative of a point class. It uses the point
identifications and the commuting Lie projections to obtain the
desired equality on that class, then uses extensionality of
homomorphisms.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The functoriality argument is in Proposition B.10.16 (printed p. 694,
PDF p. 725). It uses Corollary 2.10.10 (printed p. 124), the point
filtration properties of Proposition B.10.10 (printed p. 690), Lemma
A.5.13(4) (printed pp. 636–637), and the model square of Proposition
A.5.19(3) (printed pp. 642–643).
