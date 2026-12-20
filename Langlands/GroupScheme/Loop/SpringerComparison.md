# Evaluating an equivariant centralizer comparison on a disc

The twisting construction in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.3, p. 42, uses the comparison from Lemma 2.1.1.
`SpringerDatum.comparison` isolates the part of that construction that
works for any action with an invariant morphism \(\chi:Z\to C\), a
section \(\epsilon\) and an equivariant group morphism from the
pullback of the stabilizer of \(\epsilon\) to the universal stabilizer.

At the disc parameter \(a\), the source group is the pullback of
the section stabilizer along \(a\). The induced family acts at points
of the invariant fibre of the reference section \(\epsilon(a)\).
`specialize_section_iff` gives the equality of parameters needed to
apply `sectionOperator` on the original space. Its unit and product
identities give a homomorphism at each point. Its fixed point,
naturality and conjugation identities, transported by the pullback
adjunction, give the remaining `CentralizerFamily` laws.

When the comparison extends the isomorphism over the open and the section
maps into that open, `comparison_stabilizer` proves that the resulting
disc homomorphism represents the stabilizer of the reference point.
For every test scheme the pullback adjunction translates the fixing
condition into the original action. `sectionOperatorEquiv_apply` then
identifies the map on points with the equivalence onto the elements
fixing that point. Injectivity gives the monomorphism and surjectivity
gives all factorizations. This is the stabilizer input to the regular
orbit of Lemma 3.3.1 on p. 42.

`comparison_hom` identifies the morphism itself. On points over the
disc, `IsSectionExtension.value_at_section` evaluates the comparison at
the section. Projecting the pullback comparisons to the original group
then gives the same map as base change of `fibreInclusion`. The point
equivalence for base change and Yoneda give equality of group morphisms.
