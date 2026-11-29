# Weil tensor and the transported Frobenius structure

`AlgebraicGeometry.ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso`
compares tensoring with a fixed native Weil sheaf \(L\) to tensoring with
its image under the condensed coefficient equivalence. On the condensed
side the tensor uses the monoidal structure on inverse Frobenius direct
image transported from Frobenius inverse image. This is the monoidal
structure used in geometric-fibre descent.

The comparison for a given tensorator requires its formula on the relative
tensor projections. The adjunction-induced strong structure on direct image
along an isomorphism has that formula by
`CondensedRing.tensorObjπ_moduleLowerStar_μ_hom`. For inverse Frobenius,
`CondensedRing.upperStarIsoLowerStarInv_transport_eq` identifies the
adjunction-induced structure with the transported structure.
`tensorFunctorCompToCondensedIsoOfTensorator` then gives the desired
natural isomorphism with equivariant components.
