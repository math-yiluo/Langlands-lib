# Scalar multiplication and extension of the regular module in degree zero

The scalar comparison starts in the abelian category of pro-étale module
objects on a scheme `Y`. The map of condensed coefficients `a : Λ ⟶ Λ'`
comes from `upperStarFromPoint Y`. Functoriality of global sections for
this monoidal functor proves `Γ_map_coefficientMap_condensedRingScalarSections`.
It says that the constant section defined by `s` maps to the one defined
by `Γ(a)(s)`.

`leftDerivedExtendScalarsSingleRegularIso_inv_comp_map` proves the same
transport identity for endomorphisms of the regular module in degree zero.
The source comparison `leftDerivedExtendScalarsSingleRegularIso` uses
flatness of the regular module to compute derived extension on the single
complex. Naturality on flat objects carries the endomorphism through this
isomorphism. The abelian comparison
`Mod.extendScalarsObjRegularIso_inv_comp_map` of weil-conjectures transports
multiplication by a section along scalar extension. Applying the single
functor to this identity and using the comparison of constant sections
gives the claimed equation.
