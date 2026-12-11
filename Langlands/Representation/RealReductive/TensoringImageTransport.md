# Transport of a tensoring image

A Lie equivalence induces a bijection of the centers of the universal
enveloping algebras. `envelopingCenterEquiv` restricts the induced maps
for the Lie equivalence and its inverse to the centers.
`mem_generalizedEigenspace_iff_of_intertwines` transports a central
character by precomposition with this bijection. An injective
intertwiner preserves and detects the vanishing of every power of the
corresponding shifted central operator. Surjectivity on the centers
allows the generalized eigenspace condition to use all central elements
on each side.

`IsTensoringImage.transport` uses the tensor product of the linear
equivalences on the two factors. The factor intertwining identities
give the compact and Lie intertwining identities on pure tensors
and extend by additivity. Composing the original injection with the
domain equivalence and the inverse tensor equivalence gives the new
injection. Its range is the transported generalized eigenspace.
