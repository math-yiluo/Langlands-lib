# Fixed apartments for special tori

`compareSpecialTorus` uses maximal split torus conjugacy over the unramified
field to put the prescribed torus into a translated chart of the original
upper building. The valuation class and its centralizer compatibility are
transported by the conjugacy. `conjugateReducedBuildingEquiv_galois`
identifies the two coefficient actions and the same equivalence preserves
the original rational-point action.

The transported lift is fixed by both the coefficient action and the
unramified units of the common split torus. The theorem
`unramifiedTorusUnitFixedApartment` gives a point in the original apartment.
The comparison of the semilinear and coefficient actions identifies the
range of the reference lift with the coefficient-fixed locus in the
apartment. This gives a preimage of the point in the lower reference
apartment. `ReferenceApartmentDescent.eq_on_apartment_of_affine_chart`
then identifies the two building embeddings there.

The apartment equivalence transports the range of the second chart, and
injectivity of the quotient equivalence reflects coefficient fixation.
The comparison of actions expresses the resulting fixed locus in the
semilinear action; for points of a translated chart this is the private lemma
`semilinearFixed_translated_iff`. `apartment_linear_comp_mkQ` computes the derivative of
the second chart on cocharacter representatives. Pulling it back by the
inverse apartment equivalence composes the cocharacter map with the inverse
torus isomorphism. The transported affine roots correspond by pullback, and
composing each root with the inverse apartment equivalence and the second
chart gives its restriction along the transported chart.

`hasUnramifiedApartmentComparison` moves the result to every rational
translate. A torus in a translated chart is conjugated back to one
containing the original split torus. Rational points stay fixed under
scalar extension and coefficient conjugation, so translation intertwines
the comparisons and their fixed loci.

This implements the comparisons in Kaletha and Prasad, §§9.2.2–9.2.3 and
Propositions 9.3.13, 9.3.16 and 9.4.28, with affine roots in the set form.
