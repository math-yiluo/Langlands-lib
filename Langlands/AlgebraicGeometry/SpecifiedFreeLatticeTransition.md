# Transition entries of a specified free lattice

Let `a : Λ ⟶ Λ'` be a monoid morphism of commutative condensed coefficient rings,
and write `Ext` and `Res` for extension and restriction of scalars along the induced
map of condensed coefficient rings on a scheme.

`extendScalarsFiniteFreeIso_hom_comp_π` and `ι_comp_extendScalarsFiniteFreeIso_inv`
describe the identification `Ext(Λ_Vⁿ) ≅ Λ'_Vⁿ` on projections and summands.
`mono_extendRestrict_unit_finiteFree` shows that the unit `Λ_Vⁿ ⟶ Res(Ext(Λ_Vⁿ))`
is a monomorphism when `a` is.

For a frame `b : Λ_Vⁿ ≅ p^* M` of a module `M` over `Λ`, `extendScalarsCoverBasis`
is the frame `Λ'_Vⁿ ≅ p^* (Ext M)` obtained by extending scalars and using the
canonical compatibility of extension of scalars with pullback. The theorem
`extendScalarsCoverBasis_unit` identifies `b` followed by the pullback of the unit
`M ⟶ Res(Ext M)` with the lattice spanned by the extended frame.

`finiteFreeTransitionOnOverlap` is the transition between two frames on a fibre
product `P = V ×_S W`, written as a map between standard free modules on `P`.
Let `e` and `e'` be frames of a module `L` over `Λ'` on `V` and `W`, and let
`b` and `b'` be frames of a module `M` over `Λ` with a map `M ⟶ Res L` that sends
`b` and `b'` to the lattices spanned by `e` and `e'`. Then
`extendScalars_map_finiteFreeTransitionOnOverlap` states that extending the scalars
of the transition of `b` and `b'` gives the transition of `e` and `e'`. The proof
compares the pulled back lattice inclusions through the comparison isomorphism
of the square of pullbacks, using the compatibility of this comparison with
restriction of scalars. Their adjoints for extension and restriction of scalars
then identify the extended transition with the transition of `e` and `e'`.

`finFreeEntry_extendScalars` reads such an identity on individual entries: the
entries of the extended map are the images of the original entries under the
coefficient map on global sections. When `a` is a monomorphism,
`finFreeEntry_of_extendScalars` recovers each original entry from its specified
image.
