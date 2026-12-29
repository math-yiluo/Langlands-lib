# Residue comparison at the origin

`OriginMatrices.ResidueComparison` specifies the point and tangent maps
needed in [the lifting criterion](FacetOriginLifts.md) by the matrices in
[the common representation](FacetOriginMatrices.md). Write $O$ for the
integers of the separable closure and $e$ for the frame's isomorphism from
its residue field to $\bar k$. The two maps must identify the point matrix
and the differential of the integral representation with the corresponding
split chart matrices after applying $e$ entrywise.

`nonempty_residueComparison` takes `ChevalleyFieldComparisonStatement` as a
hypothesis. The residue field is algebraically closed by transport along
$e$. Choose a Chevalley group for the first datum over that field. Invert
the [neutral model's fibre identifications](../../GroupScheme/ChevalleyIntegral/NeutralFibres.md),
apply the field comparison, then use the pinned isomorphism of the second
Chevalley group with the scalar extension of the split chart group. Finally
use the base change equivalences on points and tangents. The two matrix
identities follow by cancelling the equivalences and applying the matrix
formulas for the neutral model and the field comparison.

The point matrix determines the point by monicity of the Chevalley embedding.
The tangent matrix is injective by `Z_injective`. Thus entrywise scalar
compatibility proves semilinearity. For equivariance, both adjoint actions
become matrix conjugation, by `pinnedLieMatrix_adjoint` after base change
and `tangentMatrix_conjugation` on the integral representation. Entrywise
transport preserves products and the inverse of an invertible matrix.
