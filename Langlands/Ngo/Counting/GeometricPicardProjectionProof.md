# Realizing the action and projection on twists

`geometricPicardProjection` proves `GeometricPicardProjectionStatement`
for the point comparison in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §8.2.3.

Apply `picardPointsTwists` to the model on the disc, using commutativity
of its generic fibre and smoothness under base change. The resulting
isomorphism sends the coset of a point to its framed twist. Conjugate
`picardAut` by this isomorphism. The formula on representatives follows
from `picardAut_class`, and it determines the action uniquely because the
coset map and the comparison are both surjective. `actionOnClasses` proves
this argument for a general surjective map to a group.

For a bounded torus model, apply the same point comparison to its neutral
model. The morphism `toNeutralModel` extends the generic identity, so
`picardPointsTwists` supplies a map of coset groups corresponding to
extension of torsors. Its value on each representative agrees with
`neutralProjection_class`. This gives the required equality everywhere,
again by surjectivity of the coset map. To lift a geometric twist in the
target, first use the comparison for the neutral model, then the
surjectivity of the neutral projection, and finally the comparison for the
source model.
