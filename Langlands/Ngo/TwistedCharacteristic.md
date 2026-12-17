# Characteristic morphism and Kostant section in outer frames

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.3.3, p. 11,
obtains the characteristic morphism and its section (1.3.4) by twisting
both maps. Here a split pinning supplies a root datum, identified by an
isomorphism `e` with the datum used to construct a `ToralTwist` over a
scheme over the field. The group twist uses the same torsor and a group
action on the split group, pulled back from the field. The three Lie models
represent the Lie functors of the original group, its base change and the
twist of the base change.

`ToralTwist.descendKostant` takes a split characteristic morphism χ, a
Kostant section ε and the two equivariances over the field. The latter
compare the differential of the group action with the action on the
toral quotient after identifying the two root data. These are explicit
hypotheses. The construction transports the equations to the relative
Lie scheme using `relativeCharacteristic_natural` and
`relativeSection_natural`, then applies `TwistedSpace.SectionPair.descend`.
The resulting `ToralTwist.KostantPair` is unique for the given data.
`section_comp` cancels the two changes of root datum and uses the split
section identity. `adjoint` applies invariance of the relative
characteristic map and the equivariance of the Lie charts.

The equivalences `TwistedGroup.splitLieFrame` and `ToralTwist.splitBaseFrame`
read points in a frame as points over the original field. The formulas
`characteristic_frame` and `section_frame` follow from the chart laws by
the pullback adjunction. Pulling back the open of unit discriminant defines
`KostantPair.regularSemisimple`. The lemma `splitBaseFrame_regular` uses
preservation of the discriminant open under the root datum isomorphism.
Together with the characteristic formula it identifies the open in each
frame with the split regular semisimple locus. Adjoint invariance follows
from invariance of the characteristic map.

Finally `image_frame` reads the section image on framed tests as the fixed
points of the split retraction. For affine tests `image_affine` therefore
identifies it with the translate of the scalar extension of the principal
centralizer by the lowering vector, as specified by `InKostantSlice`.
