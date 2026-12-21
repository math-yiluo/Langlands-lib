# Connectedness of the unitary part of the dual group

For a reductive matrix model `L`, `isConnected_dual_unitary` proves that the intersection of `L.dual` with the unitary group is connected as a subset of the ambient complex general linear group. The argument applies the connectedness theorem for maximal compact subgroups of connected real reductive groups to a realization with the usual conjugate transpose.

## Choosing the involution

`MatrixLGroup.IsReductiveModel.exists_realReductiveGroup` in `StandardOutKernel.CompactCentralizer` gives a real reductive realization of the dual group whose map into the units is the inclusion. Its conclusion specifies no particular involution. To use the standard involution, first observe that the dual group is open in its real polynomial envelope inside `glComplex L.n`. Indeed, each equation of the given realization is a real polynomial function vanishing on the dual group. Therefore the envelope is contained in the hull of the realization. Its open range condition pulls back under the continuous inclusion of the envelope into the hull, proving `dual_open_envelope`.

The dual group is stable under the Cartan involution of `glComplex L.n` because it is closed under inversion and conjugate transpose. The construction `reductiveOfOpenEnvelope` now gives a realization with conjugate transpose as its involution and with the same inclusion of the dual group. Its maximal compact subgroup is characterized by $g^*g=1$, precisely matrix unitarity.

## Connected image

The model supplies connectedness of the dual group. `RealReductiveGroup.connectedSpace_maximalCompact` in `EulerPoincareOrbitalReductionProof` gives connectedness of the maximal compact subgroup via the Cartan decomposition. Its continuous inclusion into the ambient general linear group has range exactly the intersection in the statement. This proves connectedness of that set.
