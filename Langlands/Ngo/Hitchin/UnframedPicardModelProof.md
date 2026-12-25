# Bounding sections by the normalized comparison

`unframedPicardOfComparison` proves `UnframedPicardOfComparisonStatement`
for the passage to unframed classes in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§4.8–4.9 and 5.6.

The smooth geometrically connected curve over the field is integral.
The nonempty open of agreement is therefore schematically dense, and
its inclusion is quasi-compact by Noetherianity. The projection from
the curve over any test scheme to the curve is flat since the test
scheme is flat over the field. Thus the open remains schematically
dense after this pullback.

On the open, pullback adjunction identifies composition with \(J\to K\)
on sections with composition by an isomorphism. Consequently two
sections with the same image agree there. Separatedness of \(J\)
extends equality across the schematically dense open. This gives
`injective_on_sections`, which also applies to arbitrary flat tests
over the original scheme.

The group homomorphisms on sections composed with the representing
equivalences for \(K\) give the required natural injection into a
finite étale group. Applying `UnframedPicardPremise` to that injection
gives the conditional existence assertion. The proof of the section
bound is independent of that premise.
