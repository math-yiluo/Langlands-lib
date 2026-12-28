# Transport of frames along Picard arrows

For the quotient description in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §4.5.6 and Proposition 4.5.7 (pp. 62–63), the torsor
of frames must vary functorially with the unframed object. This module
derives that functoriality from the isomorphism in a lift. It uses a
fixed field-valued parameter, smooth coefficients and a
`RigidifiedRepresentation` of the framed classes.

For a Picard arrow $f:Q\to R$, `mapLift` keeps the framed class and
postcomposes the identifying isomorphism with the pullback of $f$.
`postLift_restrict` proves that this operation commutes with restriction
on schemes over the test. In the composite defining the difference of
two lifts, the pullback of $f$ cancels with its inverse. Thus
`mapLift_difference` implies compatibility with translation by the
marked group.

Evaluating this operation at the universal lift gives `mapFrameSpace`.
The formula `frameRep_mapFrameSpace` computes its value on any point,
so that the identity, composition, and equivariance laws follow from
those on lifts. Transport along the inverse arrow gives the inverse
scheme map. The first coordinate stays fixed, hence these torsor
isomorphisms respect the maps to the rigidified group.

`toFrameQuotient` is the resulting functor on the fibre over any fixed
test scheme. Its target is the groupoid of scheme torsors for the
base-changed marked group equipped with an equivariant map to the
base-changed rigidified group.
