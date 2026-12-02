# Building comparison along a group isomorphism

`ValuationBuildingData.isoComparison` identifies the reduced buildings of two local-field
valuation-building data along an isomorphism of their groups over the same field.
`IsoComparison` retains the building equivalence, its inverse building-isomorphism property,
and the torus and affine chart describing the image of the source base apartment. The
building map intertwines the rational-point actions along the given group isomorphism.

Conjugacy of maximal split tori gives a conjugate of the group isomorphism that identifies
the distinguished tori. Transport along this based isomorphism preserves the valuation
class axiom V 6. The uniqueness of the valuation class in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 6.2.6, identifies the transported
class with the supplied target apartment. The transport maps then compare the affine roots
and the reduced quotients, so the chart criterion gives the building isomorphism in both
directions. Translation by the inverse of the conjugating point restores equivariance along
the original isomorphism. In the resulting translated chart the linear part remains the
map on real cocharacters modulo their common root kernels.

The comparison is used for the identification of the iterated and direct upper base
changes in the inertia tower of Kaletha–Prasad, Theorem 12.9.2, printed pp. 463–464.
