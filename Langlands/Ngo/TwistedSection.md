# Descent of a characteristic morphism and its section

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.3.3, p. 11,
the Chevalley map and the Kostant section (1.3.4) are twisted by the same
outer torsor. This construction uses only equivariance of the two maps
and the existence of the twisted spaces. The split equivariances remain
hypotheses here.

For two objects over a scheme with left actions of a discrete group and
twists by a common right étale torsor, `TwistedSpace.SectionPair` records
two arrows between the twisted objects. In every frame their coordinates
must be the given arrows χ and ε between the original objects.
`TwistedSpace.SectionPair.descend` applies `twistMap` to the two
equivariant arrows independently. Chart uniqueness makes the type of pairs
a subsingleton. The `pullback` construction transports the chart laws
along every morphism of bases.

If ε is a section of χ, the composite in the twisted objects has the chart
law of the identity. This proves `section_comp` and gives surjectivity of
the twisted characteristic morphism on all test objects. In a frame the
endomorphism obtained by applying the characteristic morphism and then
the section is conjugate to the original endomorphism. The lemma `fixed_iff`
reflects its fixed points through the chart. Applying this to a point on
the section gives `image_iff`, which identifies the two images on framed
test objects.

`TwistedGroup.adjoint_invariant` takes relative Lie schemes representing
the Lie functors before and after twisting. Given the characteristic
chart law and invariance under the original adjoint action, it proves
invariance under the adjoint action of the twisted group. Equality of
test points can be checked after restriction to frames. There the group
and Lie charts are surjective and intertwine the two adjoint actions,
so the original invariance gives the required equality.
