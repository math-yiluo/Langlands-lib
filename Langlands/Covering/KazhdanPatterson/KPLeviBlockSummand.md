# Discrete summands on covered blocks

`KPTraceCoverData.CoveredBlockSummand` is a genuine irreducible summand of
right translation on the automorphic quotient of a single covered block.
It includes a nonzero finite right invariant measure on the quotient, with
the Borel structure induced by the ambient adelic topology. The coefficient
character is that of the ambient KP cover.

`KPDiscreteLeviBlock.ofCoveredBlock` realizes such a summand as discrete
automorphic data for the lower-rank KP cover, given covers for the blocks
and agreement of the coefficient character on the chosen block. This is
a transport construction. It assumes a discrete summand on the single
block and makes no assertion about the restriction of a Levi representation.

The construction follows from `KPLeviBlockQuotient` and `KPLeviBlockTransport`.
First `KPDiscreteLeviBlock.ofEquivariant` pushes the measure through the
inverse quotient equivalence and maps the subspace by the linear isometry
of pullback. Equivariance gives invariance of the measure and irreducibility
of the resulting subspace. Intertwining for the images of the coefficients
shows that the pullback still transforms under the specified character.
For a covered block, `fullBlockEquiv_inl` and
`blockQuotientHomeomorph_rightTranslate` provide the two compatibilities.
