# The neutral Chevalley model with its matrix representation

Fix Chevalley data on a based root datum. A `NeutralRepresentation` over a
commutative ring consists of a reductive group with a homomorphism into the
specified general linear group, a proof that it factors as an open immersion
followed by a closed subgroup inclusion through an affine group, and compatible
isomorphisms on field fibres. For every field algebra and every Chevalley group
for these data over that field, the isomorphism from the Chevalley group to the
fibre identifies the base-changed representation with the given inclusion in
GL. This formulation allows arbitrary character and cocharacter lattices.

`nonempty_neutralRepresentation` constructs this object over a Dedekind domain
with a specified fraction field, for a finite reduced root datum with finitely
generated character lattice. It uses the generic Chevalley group from
`nonempty_chevGroup` and its schematic closure in GL. The closure is smooth
by `genericModel_isSmooth`. The generic group is smooth, connected and affine,
hence integral, so `IntegralModel.exists_dedekindNeutralModel` gives a smooth
affine relative identity component with geometrically connected fibres. Its
inclusion followed by `modelInclusion` gives the required factorization.

The proof of `exists_neutralFieldIso` adapts the argument of
`isIso_neutralFieldEmbedding_of_open` in the module `NeutralFieldComparison`
to the underlying representation without choosing coordinates on the torus.
The field embedding into the closure factors through the open neutral subgroup
by geometric connectedness. The resulting morphism is a closed immersion.
The full ordered cell supplies a nonempty open inside the image in the closure.
Its inverse image in the neutral fibre is nonempty and lies in the image of the
factored morphism, since the open immersion is injective. The neutral fibre is
integral by smoothness, connectedness and affineness. Thus the closed immersion
has dense image and is an isomorphism. The representation identity follows from
`fieldEmbedding_comp`. Transporting connected reductivity along these
isomorphisms and applying `isReductive_of_fieldReductive` gives reductivity of
the single model over the base ring.
