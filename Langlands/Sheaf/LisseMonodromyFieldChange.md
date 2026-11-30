# Monodromy of lisse sheaves and change of the field of the geometric points

Module `Langlands.Sheaf.LisseMonodromyFieldChange`, namespaces
`AlgebraicGeometry.Scheme.UniversalCover` and `AlgebraicGeometry.ProEtale`.

weil-conjectures's monodromy of lisse `ℓ`-adic sheaves on a scheme `Y`,
`AlgebraicGeometry.ProEtale.universalLisseMonodromy l Y Ω`, depends on an auxiliary field `Ω`: it
transports the stalks at the geometric points `Spec Ω̄ ⟶ Y`, where `Ω̄ = AlgebraicClosure Ω`,
along the paths between their fibre functors. For two fields `Ω` and `Ω₁` these are two different
structures, and weil-conjectures compares them only on the loops induced by automorphisms of the
field. This module compares them on all loops. Given a morphism `a : Spec Ω̄₁ ⟶ Spec Ω̄` and a
geometric point `t : Spec Ω̄ ⟶ Y`, the main results are:

- `mono_comp_fieldChangeStalkIso`: the monodromy for `Ω` of a loop `g` at `t` and the monodromy
  for `Ω₁` of a loop `g₁` at `a ≫ t` are intertwined by an identification of the stalks
  `G_t ≅ G_{a ≫ t}`, whenever `g` and `g₁` correspond under the path `x ↦ a ≫ x` from `t` to
  `a ≫ t`;
- `rep_eq_self_of_fieldChange`: if the conjugate under that path of a loop `h` at `a ≫ t` acts
  trivially on `G_t` through the monodromy for `Ω`, then `h` acts trivially on `G_{a ≫ t}`
  through the monodromy for `Ω₁`.

No hypothesis is made on `a`; in particular `Ω̄ → Ω̄₁` need not be an isomorphism. The results
are internal to the Library: they follow from weil-conjectures's construction of the monodromy
on the sections over the universal covers (`Scheme.UniversalCovers.monoIso`,
`AlgebraicGeometry.ProEtale.liftStalkIso`), as described below.

## Morphisms of universal covers along paths between points over different fields

Let `Y` be a connected quasi-compact quasi-separated scheme, `K` and `K'` separably closed
fields, and `y : Spec K ⟶ Y`, `z : Spec K' ⟶ Y` geometric points. weil-conjectures's universal
cover `Ỹ_z = UniversalCover.cover z` is the limit of the pointed Galois covers `(A, a)` of `Y`
at `z`.

- `fieldTransportHom τ : Ỹ_y ⟶ Ỹ_z`, for a path `τ : F_y ≅ F_z` of fibre functors
  (`Scheme.FiniteEtale.fiber`): its component at `(A, a)` is the `Y`-morphism `Ỹ_y ⟶ A`
  corresponding to the point `τ⁻¹ a` of the fibre of `A` at `y` (`UniversalCover.toObj`). For
  `K = K'` this is the definition of weil-conjectures's `UniversalCover.transportHom`, which is
  stated for points with values in one field.
- `fieldTransportHom_toObj`: for a finite étale `P` and `x ∈ F_z(P)`, the composite of
  `fieldTransportHom τ` with the `Y`-morphism `Ỹ_z ⟶ P` corresponding to `x` is the
  `Y`-morphism `Ỹ_y ⟶ P` corresponding to `τ⁻¹ x`.
- `fieldTransportHom_proj`: `fieldTransportHom τ` is a morphism over `Y`.
- `transportHom_comp_fieldTransportHom`, `fieldTransportHom_comp_transportHom`: composition with
  a transport at the source or at the target is the morphism along the composite path. Both are
  checked after composition with every `toObj z P x` (`UniversalCover.hom_ext`).

## The path and the morphism of covers attached to `a`

Let `a : Spec K' ⟶ Spec K` and `y : Spec K ⟶ Y`.

- `precompPath a y : F_y ≅ F_{a ≫ y}` is weil-conjectures's `UniversalCover.liftPath` for the
  lift `a ≫ ỹ` of `a ≫ y` to `Ỹ_y`, where `ỹ = UniversalCover.pt y` is the base point.
  `precompPath_hom_app_left`: it sends a point `x` of a fibre at `y` to `a ≫ x`.
- `precompMap a y : Ỹ_{a ≫ y} ⟶ Ỹ_y` is `fieldTransportHom (precompPath a y).symm`. It is a
  morphism over `Y` (`precompMap_proj`) and sends the base point of `Ỹ_{a ≫ y}` to `a ≫ ỹ`
  (`pt_precompMap`).
- `precompMap_comp_transport_inv`: if loops `g` at `y` and `g₁` at `a ≫ y` satisfy
  `g ≪≫ precompPath a y = precompPath a y ≪≫ g₁`, then
  `precompMap a y ≫ (transport g)⁻¹ = (transport g₁)⁻¹ ≫ precompMap a y`. Both sides are the
  morphism along the same path by the two composition lemmas.

## Stalks and monodromy

Let now `Y` be locally Noetherian, quasi-compact, regular and connected, `Ω` and `Ω₁` fields,
`a : Spec Ω̄₁ ⟶ Spec Ω̄`, `t : Spec Ω̄ ⟶ Y`, and `G` a lisse sheaf on `Y`.

- `fieldChangeStalkIso a t G : G_t ≅ G_{a ≫ t}` is weil-conjectures's `liftStalkIso` for the
  lift `a ≫ t̃` of `a ≫ t`: both stalks are the sections of `G` over `Ỹ_t`, restricted along `t̃`
  and along `a ≫ t̃`.
- `liftRes_fieldChange`: the restriction of sections along `a ≫ t̃` is the restriction along
  `precompMap a t` followed by the restriction to the base point of `Ỹ_{a ≫ t}`
  (`pt_precompMap` and the functoriality `resOver_comp` of restriction).
- `mono_comp_fieldChangeStalkIso`: the main comparison stated above. The monodromy of a loop is
  characterised on sections over the universal cover: restriction to the base point followed by
  the monodromy is the transport of sections `transportRes` followed by restriction to the base
  point (`Scheme.UniversalCovers.ptRes_app_comp_monoIso_hom_app`), and restriction to the base
  point is an isomorphism for lisse sheaves (`isIso_ptRes_app`). By
  `precompMap_comp_transport_inv` the restriction along `precompMap a t` intertwines the
  transports of sections along `g` and `g₁`. Composing with `liftRes_fieldChange` and
  cancelling the restriction to the base point of `Ỹ_t` gives the statement.
- `fieldChangeStalkLinearEquiv a t G` is the `ℚ̄_ℓ`-linear equivalence of stalk spaces
  underlying `fieldChangeStalkIso`, and `fieldChangeStalkLinearEquiv_monoLinear` is the
  comparison for the linear transports `LisseMonodromy.monoLinear`.
- `rep_eq_self_of_fieldChange`: the statement on trivial actions above, for the monodromy
  representations `LisseMonodromy.rep`. The loops
  `Aut.autMulEquivOfIso (precompPath a t).symm h` at `t` and `h` at `a ≫ t` correspond under
  `precompPath a t`, so the linear comparison applies.

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
