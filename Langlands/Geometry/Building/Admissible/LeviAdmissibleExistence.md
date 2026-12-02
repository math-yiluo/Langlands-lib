# Admissible maps for Levi inclusions with arbitrary base tori

The defining split torus factors centrally through its Levi centralizer and
therefore through every maximal split torus of the Levi. This puts the ambient
centralizer of a maximal split torus of the Levi inside the Levi, so its maximal
splitness holds in the ambient group as well. A cocharacter of the defining
split torus with the same centralizer then factors through the common maximal
split torus.

For arbitrary supplied ambient data, rational conjugacy and the based transport
of Axiom 4.1.4 give ambient data at the common maximal split torus.
`exists_isAdmissibleEnlargedMap_torusCentralizer` uses `admissibleComposition`
to compose the common-torus map with the change of base torus. The change of base
torus applies the inverse of the transported building equivalence, followed by
the action of the conjugating element. This cancels the inner automorphism on
rational points. On apartments its derivative is given by the inverse torus
isomorphism. The passage from reduced to enlarged buildings uses the
central-factor map of the identity homomorphism.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §9.7.5
(printed pp. 371–372 / PDF pp. 402–403) and §14.3 (printed pp. 496–497 /
PDF pp. 527–528). Source ID `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
