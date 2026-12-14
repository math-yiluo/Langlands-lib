# Tensor levels from local Haar measures

`SimilitudeTensorLevel.ofProduct` constructs the level used by the global tensor tests of an affine group scheme locally of finite type over a number field. The inputs are compact open subgroups at the finite places whose product condition on finite adelic points is compact and open, and local Haar measures giving the subgroups volume one outside a specified finite set. Both the local measures and the local subgroups are retained exactly.

This construction derives the two product identities of `SimilitudeTensorLevel` from Haar uniqueness. Give the finite adelic product level the product of the retained volumes. This is positive and finite by openness and compactness. Enlarging the retained set leaves that product unchanged. Each local point embeds into the adeles with all other coordinates one. Its finite component gives the independent lift needed by `similitudeLevelHaar_cylinder`, proving the identity for every larger finite set and every measurable rectangle there.

The adelic splitting transports the global Haar measure to a Haar measure on the product of infinite and finite adelic points. Compare it with the product of the default infinite Haar measure and the finite measure just constructed. Absorb the positive comparison scalar into the infinite factor to give the exact global product identity.
