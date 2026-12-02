# Central translations comparing admissible Levi embeddings

`IsAdmissibleEnlargedMap.exists_eq_comp_centralTranslate` compares two admissible
maps for the same homomorphism that sends the base maximal split torus onto a
maximal split torus of the target. It gives the central translation comparison
needed for the uniqueness in Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Proposition 14.3.1, printed p. 496 (PDF p. 527). The common
image and central translation properties of Levi embeddings are discussed in
§9.7.5, printed pp. 371–372 (PDF pp. 402–403).

Align the two chart maps on the base enlarged apartment using
`IsAdmissibleEnlargedMap.exists_chartEquiv`. Composing the second chart map
with the inverse of the first gives an endomorphism that commutes with every
translation. Its displacement at one point gives a single translation vector
for the entire apartment.

Equivariance of the admissible maps and injectivity of the first map and the
source chart make this translation commute with the source normalizer.
Its reduced component is an equivariant affine equivalence with identity
derivative. Opposite rank-one factor pairs give preservation of all root
valuations by
`KPApartmentData.val_eq_of_equivariant_affineEquiv_of_hasOppositeFactorPairs`,
so the reduced component fixes every point. The remaining displacement acts
by `centralTranslate` on the enlarged source building. The two maps agree up
to this translation on every translated apartment by rational equivariance.

Source ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
