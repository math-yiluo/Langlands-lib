# Scalar extension of associated sheaves on étale torsors

`isIso_associatedExtendScalarsComparison` proves that the canonical map from
extension of an associated sheaf to the associated sheaf of the extended action
is invertible on a finite geometric étale torsor. The ring map is any homomorphism
of commutative rings in the coefficient universe.

The proof uses the tautological evaluation of invariant sections on the torsor.
Its restriction to the small étale site of the cover is obtained from the slice
site via `EtaleSlice.moduleSheafEquivalence`. Both evaluation maps are
isomorphisms by `associatedEvaluation_bijective` and
`etaleTorsorSectionSplitting`. The inclusion equation for the scalar extension
unit and naturality of graph evaluation identify the restricted comparison, by
adjunction, with scalar extension of the evaluation map. Restriction to this
surjective étale cover detects isomorphisms.

`isIso_constantAssociatedExtendScalarsComparison` applies this result to a
constant module action and composes with the constant-sheaf scalar comparison
`constantExtendScalarsIso`. The comparison is the same map whose tensor unit is
described by `constantAssociatedScalarChange_unit`.
