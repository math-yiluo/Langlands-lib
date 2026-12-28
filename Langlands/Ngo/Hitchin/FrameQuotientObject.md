# The quotient object of an unframed Picard torsor

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), describes the Picard stack as the quotient
of the rigidified group by change of trivialization at the mark. This
module constructs the object assignment from the Picard stack to that
quotient at a fixed field-valued parameter. It assumes a smooth coefficient
group and a `RigidifiedRepresentation` of the framed classes.

For any scheme `T` over the parameter field and any torsor `Q` in the
Picard fibre, `framePresheaf` classifies a framed class together with an
isomorphism from its underlying family to the pullback of `Q`. By
`MarkedTests.frameSpaceIso` these data are represented by the restriction
of `Q` to the mark over `T`. Its projection to `T` is fppf by base change.

`translateLift` sends a lift to the unique lift at a prescribed difference
from it. The composition and restriction laws for `frameDifference` give
a simply transitive left action `liftAction` on this presheaf. Realizing
it on the representing scheme gives `frameTorsor`. The first coordinate
of a lift transforms by the framing action. Its value at the universal
lift therefore determines an equivariant scheme morphism `frameMap`
to the base change of the rigidified group.

`frameQuotientObject` pairs this torsor with the equivariant morphism.
It requires no global section of the torsor of frames. This construction
alone makes no claim of equivalence of stacks or of representability
of the rigidified classes.
