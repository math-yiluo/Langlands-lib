# Transport to normalized lower block induction

Consider a semidirect decomposition $P=MU$ in a locally compact
nonarchimedean group $H$, with $U$ closed. Let a continuous group
isomorphism from $H$ to a p-adic general linear group carry $P$ and $U$
to the lower block parabolic and its radical for a fixed shape. Suppose
also that a continuous isomorphism from $M$ to the indexed product of
matrix groups agrees with the ambient isomorphism after block diagonal
embedding.

`lowerInductionEquiv` identifies normalized induction on $H$ with the
pullback of normalized opposite matrix induction of the transported
Levi representation. To compare projections, `lower_projection` uses
that the inverse of the projected Levi element times the original
element lies in the radical. On matrices this radical is the image of
the kernel of the lower block projection. For the positive half of the
Haar modulus, `lower_half` composes the ambient isomorphism with inverse
transpose and applies `closedHalfCharacter_transport` to the upper
matrix radical. `generalLinearModulusCompatibility` computes the upper
half modulus and `parabolicHalfModulus_oppositeToUpperInverseTranspose`
identifies its pullback with the lower one. These two identities let
`precomposeSmoothInducedGroupEquiv` compare the spaces of smooth
functions with their normalized covariance conditions.

`lowerInduction_surjective` allows a surjective intertwiner along the
Levi chart with source and target in different carrier universes. The
map becomes an ordinary matrix Levi intertwiner after pullback by the
inverse Levi chart. Apply `normalizedOppositeParabolicInducedMap_surjective`
to it and compose with the preceding equivalence to get a surjective
intertwiner along the ambient chart.
