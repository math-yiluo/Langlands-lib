# Local support from actual normalized induction factors

`Langlands.Automorphic.IsobaricData.exists_localSupport_of_normalizedInduction`
attaches the support of an actual cuspidal local component given as an
irreducible normalized product. This is a comparison of the local support
relation of `IsobaricLocalSupport` with the actual induction factors used in
`UnitaryInductionSupport`.

The proof pulls back the actual induction equivalence along the completion
isomorphism using `canonicalNormalizedProductInducedFieldEquiv`. It chooses
representatives of the pulled-back block classes in the prescribed carrier
universe and uses the resulting block intertwiners to identify the two
normalized products. The transported product is irreducible and witnesses
its own support by the same factors, using the identity map for the
subquotient condition. The support multiset and the transported lattice
element sum the same positive-rank classes, with one summand for each
block occurrence.
[Field pullback of normalized induction](../Representation/Induction/BlockFieldTransport.md)

`exists_localSupport_of_family` combines these attachments for a finite family
indexed by the occurrences of the cuspidal classes of the isobaric datum.
It sums the support multisets and uses additivity of `localSupportLattice`
to identify the result with the sum of the individual lattice elements.
[Support lattice](IsobaricSupportLattice.md)
