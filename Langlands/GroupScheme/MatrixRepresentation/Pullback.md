# Pullback of a matrix representation and its differential

`MatrixRepresentation.pullAlong` abbreviates
[`MatrixRepresentation.baseChange`](../Rational/ValuedRepresentationBaseChange.md).
This operation pulls back a representation along a morphism of affine schemes, then uses
`GeneralLinear.baseChangeIso` to return to the same matrix indices over the
new ring. `isImmersion_pullAlong` uses stability of immersions under base
change and composition with an isomorphism.

`pullAlong_comp` identifies two successive pullbacks with the direct one
through `Descent.pullbackComparison`. The comparison for GL follows by testing
points and then individual entries, as in `GLFrame.ComparisonProof`. The
entry is the pullback of its coordinate section, and the equality of the
underlying composites follows from `Descent.pullbackComparison_hom_fst`.
Naturality of the comparison then gives the identity for the representation.

For an algebra tower, `affineMatrix_pullAlong` shows that passing from a point
on the pullback to the corresponding point on the original group leaves the
matrix unchanged. The proof compares entries on global sections, using
`Lie.affineBaseChangeEquiv_left` to identify the underlying scheme map. The
isomorphism between the algebra and the global sections of its spectrum then
reflects the entrywise equality. Applying the point formula to dual numbers
and taking the coefficients of the infinitesimal part gives
`kernelDifferential_pullAlong`.
