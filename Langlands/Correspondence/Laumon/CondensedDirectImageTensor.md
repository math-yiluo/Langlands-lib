# Monoidality of direct image for condensed modules

Let \(\Lambda\) be a commutative condensed ring and let \(e:X\simeq Y\) be an
isomorphism of schemes. In the namespace `AlgebraicGeometry.ProEtale.CondensedRing`,
`moduleLowerStarStrongMonoidalOfIso` gives the strong monoidal structure on \(e_*\)
whose lax structure is `moduleLowerStarMonoidal`. The unit is the adjoint
transpose of the oplax unit of inverse image. The tensorator is the adjoint
transpose of the composite of the inverse-image cotensorator and the tensor
product of the two counit components. Both maps are invertible because the
adjunction is an equivalence and inverse image is strong monoidal.

`upperStarIsoLowerStarInv_transport_eq` identifies the adjunction-induced
monoidal structure on \((e^{-1})_*\) with the transport of the strong monoidal
structure on \(e^*\) along `upperStarIsoLowerStarInv`. For the common right
adjoint \(e_*\), the unit of \(e^*\dashv e_*\) is monoidal by the monoidal
adjunction. The unit of \((e^{-1})_*\dashv e_*\) is monoidal by direct-image
composition, transport along \(e\circ e^{-1}=\mathrm{id}_Y\), and the
direct-image identity comparison. The latter is the mate of the monoidal
inverse-image identity comparison. Whiskering the comparison of left
adjoints on the right with \(e_*\) gives the first adjunction unit inverted
and followed by the second. Faithfulness and strong monoidality of \(e_*\)
then give `upperStarIsoLowerStarInv_isMonoidal`. Its unit and tensor equations
identify the two strong monoidal structures.

For any morphism \(f:X\to Y\), `tensorObjπ_moduleLowerStar_μ_hom` computes the
lax tensorator of module direct image on the projection from the tensor of
the underlying sheaves to their relative tensor product. The composite is
the lax tensorator of ordinary direct image followed by direct image of the
relative tensor projection on \(X\). The proof compares the adjoints of the
two composites. The relative tensor projection is compatible with the
inverse-image cotensorator by `map_tensorObjπ_upperStarUnitHom_δ_hom`.
Precomposing the underlying module counit with the unit of extension of
scalars gives the sheaf counit, by transposing the identity of the direct
image in both adjunctions.

The constructions use the inverse and direct images and adjunctions in
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar`, the
composition and congruence laws of `CondensedModulePushforwardMonoidal`,
and the direct-image equivalence coherences of
`WeilConjectures.WeilSheaf.CondensedModelBaseChangeCoherence`. These modules
are from the weil-conjectures dependency at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The isomorphism case applies in
particular to inverse geometric Frobenius direct image.
