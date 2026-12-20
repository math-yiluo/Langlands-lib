# Change of coefficients for Picard products and twists

This is the group and twisting part of the change of coefficients in
Ngô §3.5.1. As in `FramedScalars`, consider specializations of a group
scheme along two discs related by extension of the coefficient ring.
Suppose both specializations are commutative, affine, flat and locally of
finite presentation. `DiscScalars.picardIso` upgrades the natural bijection
of framed classes to an isomorphism of the corresponding local Picard
functors, with the original one evaluated by forgetting the new scalars.

Indeed, choose a contracted product of two framed representatives.
Changing the group by the comparison isomorphism transports the contracted
product, including the frame given by the image of the pair of frames.
The multiplication formula on representatives then gives `equiv_mul`.

For a second group with its own two specializations, assume that the
homomorphisms from the first group to the second commute with the
comparison isomorphisms on the test disc. `integral` transports an
integral action on a framed torsor by restricting along the inverse
comparison. Commutation of the actions follows by evaluating on points.
The square of homomorphisms gives the required inverse translation formula
at the frame. `changeTwist` transports any chosen twist for this action.
Its output torsor changes group, and its quotient map stays the same.
Invariance, equivariance and the isomorphism condition on pairs therefore
hold for the transported quotient.
