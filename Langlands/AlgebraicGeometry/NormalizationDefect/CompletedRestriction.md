# Restricting normalization quotient sections to a completed base

`Defect.completed_pull` compares the global restriction `Defect.pull`
with the germ map of the direct image of the normalization quotient. It
applies to a pair of finite morphisms over a locally Noetherian base and
a change of base to a completed local spectrum. It assumes finite length
for the stalk of the direct image at the centre. The quotient on the
changed cover is formed from the base change of the given finite morphism.
The assertion uses no separate normalization property for that morphism.

For the canonical pullback, `NormalizationQuotient.quotient_comparison`
identifies the pulled-back quotient with the new quotient. The adjunction
identity in `Defect.transport_adjunction` identifies the map as the one
induced by the commutative square of finite morphisms. Affine pushforward
commutes with base change on the quasi-coherent quotient, so the resulting
comparison of direct images is an isomorphism. On top sections its adjunct
is `Defect.pull`, since the pushforward comparison around the square acts
as the identity there. Composing with `Defect.completed_germ` gives the
claimed equivalence and its formula on germs. Finally the pullback
isomorphisms and functoriality of `Defect.pull` give the result for arbitrary
Cartesian presentations.
