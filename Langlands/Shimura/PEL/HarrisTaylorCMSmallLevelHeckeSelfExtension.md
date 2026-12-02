# Scalar extension of a tower to its own coefficient field

`fixedVectorsHeckeEquiv` restricts a representation equivalence to
the vectors fixed by a subgroup. The underlying equivalence is
`fixedVectorsEquiv`, and `fixedVectorsMap_heckeAct` supplies linearity
over the level Hecke algebra.

For a commutative coefficient ring \(R\) the left tensor unitor
\(R\otimes_R V\simeq V\) intertwines the extended representation and
the original representation by `lid_baseChangeRepresentation`.
Restricting it to fixed vectors gives
`fixedVectorsSelfExtensionHeckeEquiv`.

In the small-level tower, postcomposition by this equivalence
identifies the Hecke Hom space with target the fixed vectors of
the extended tower with the Hecke Hom space using the original tower.
`nontrivial_towerHeckeMultiplicity_self_iff` transfers nontriviality
in both directions by the resulting additive equivalence.
