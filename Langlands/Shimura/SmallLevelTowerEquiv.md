# Identifying a tower over sufficiently small levels with a given representation

The module `Langlands.Shimura.SmallLevelTowerEquiv` gives a criterion for the colimit of a
presheaf over the sufficiently small levels of an algebra with involution to be isomorphic, as a
representation of the finite-adelic points, to a given representation, and applies it to
complexified finite powers of a presheaf. It is pure algebra on the Library's tower construction
`SmallLevelGaloisTower.towerAction` (module `Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelGaloisTower`).

## Finite powers of direct sums

For a finite type `I` and a family of modules `N χ` indexed by `X`, `piDirectSumToProd I N` is
the linear map `(I → ⨁_χ N_χ) → ⨁_{(j, χ) ∈ I × X} N_χ` sending the `j`-th coordinate to the
summands indexed by `j`. `prodDirectSumToPi` is a left inverse
(`prodDirectSumToPi_piDirectSumToProd`), so `piDirectSumToProd` is injective
(`piDirectSumToProd_injective`); `piDirectSumToProd_single_lof` computes it on a single summand
vector in a single coordinate, and `piDirectSumToProd_lmap` says that it intertwines a family of
endomorphisms `f χ` applied in each coordinate with `f χ` on the summand `(j, χ)`.

`piRight_baseChange_pi`: under `A ⊗_k (I → M) ≅ (I → A ⊗_k M)` (`TensorProduct.piRight`), the
scalar extension of the coordinatewise map of `β : M → M'` is the coordinatewise scalar extension
of `β` (checked on pure tensors).

`piPresheaf I H` is the pointwise power `X ↦ (I → H(X))` of a functor `H` to `k`-modules.

## The criterion

Let `F` be a level-trivial presheaf of `R`-modules with an action of `Γ` on the sufficiently
small levels of `σ`, `τ` a representation of `G(A_f) = σ.FiniteAdelicPoints` on `M`, and
`ℓ U : F(U) → M` linear maps with

  `ℓ V (F(b) x) = τ((unop b.element)⁻¹) (ℓ U x)` for every transporter `b : V ⟶ U` (`hnat`).

`towerDesc_injective`, `towerDesc_comp_representation`, `exists_apply_eq_of_iSup_range_eq_top`,
`towerEquivOfLegs` and `towerEquivOfLegs_ι_apply` assume in addition that sufficiently small
levels exist (`[Nonempty σ.SmallLevelCategory]`). This is used through `exists_ι_apply`, which
writes every element of the tower as the class of an element of some level, and, in
`exists_apply_eq_of_iSup_range_eq_top`, to pass from the supremum of the directed family of
images to a single image.

- `legsCocone` is the cocone with legs `ℓ U` on the diagram whose colimit is the tower; its
  compatibility with inclusions of levels is the case of `hnat` with element `1`. `towerDesc` is
  the induced linear map from the tower to `M`, and `towerDesc_ι_apply` says that it sends the
  class of `x ∈ F(U)` to `ℓ U x`.
- `towerDesc_injective`: if sufficiently small levels exist and every `ℓ U` is injective, so is
  `towerDesc`, because every element of the tower is the class of an element of some level
  (`exists_ι_apply`).
- `towerDesc_surjective`: if every vector of `M` is some `ℓ U x`, `towerDesc` is surjective.
- `towerDesc_comp_representation`: if sufficiently small levels exist, `towerDesc` intertwines
  the action on the tower with `τ`.
  An element `g` acts on the tower through the transporter with opposite element `op g⁻¹`
  (`towerAction_representation_ι_apply`), whose ordinary element `(unop (op g⁻¹))⁻¹` is `g`.
- `range_le_range_of_le`: the image of `ℓ U` is contained in that of `ℓ V` for `V ⊆ U`, since
  the inclusion has element `1`; so the images are directed (the intersection of two
  sufficiently small levels lies in each of them and is again sufficiently small), and
  `exists_apply_eq_of_iSup_range_eq_top` shows that, if sufficiently small levels exist and the
  images span `M`, every vector lies in a single image.
- `towerEquivOfLegs`: if sufficiently small levels exist, every `ℓ U` is injective and the
  images span `M`, `towerDesc` is an isomorphism of representations from `towerAction F hF`
  onto `τ`; `towerEquivOfLegs_ι_apply` says that it sends the class of `x ∈ F(U)` to `ℓ U x`.

## Complexified finite powers

Let `Hb` be a presheaf of `k`-modules on the sufficiently small levels, `k → ℂ` a field
extension, `Θ : ℂ ⊗_k Hb ≅ Hc` an isomorphism of presheaves of `ℂ`-modules, `τ χ`
representations of `G(A_f)` on `N χ`, and `μ U : Hc(U) → ⨁_χ N_χ` linear maps with
`μ V (Hc(b) x) = ⨁_χ τ_χ((unop b.element)⁻¹) (μ U x)` (`hμ`).

- `complexPiPresheaf Hb I` is the presheaf `U ↦ ℂ ⊗_k (I → Hb(U))` with the trivial action of
  the trivial monoid. The complexified Betti presheaf
  `PEL.HarrisTaylorCMWeilLevel.cmHarrisComplexBettiLevelCohomology` has this form.
- `complexPiLeg U` is the composite
  `ℂ ⊗_k (I → Hb(U)) ≅ (I → ℂ ⊗_k Hb(U)) → (I → ⨁_χ N_χ) → ⨁_{(j, χ)} N_χ`, applying
  `μ U ∘ Θ_U` in each coordinate (`complexPiLeg_apply`).
- `complexPiLeg_map`: these maps satisfy the transformation rule of the criterion for the
  representation `⨁_{(j, χ)} τ_χ`, by `piRight_baseChange_pi`, the naturality of `Θ`, `hμ` and
  `piDirectSumToProd_lmap`.
- `complexPiLeg_injective`: they are injective if every `μ U` is, since `Θ_U` and
  `piDirectSumToProd` are injective.
- `iSup_range_complexPiLeg`: their images span `⨁_{(j, χ)} N_χ` if every summand vector
  `lof χ n` is some `μ U y`: the vector `lof (j, χ) n` is the image of the element of
  `ℂ ⊗_k (I → Hb(U))` corresponding to `Θ_U⁻¹ y` in coordinate `j`.
- `nonempty_complexPiPresheaf_towerEquiv`: hence, assume that sufficiently small levels exist
  (`[Nonempty σ.SmallLevelCategory]`), that `I` is finite and that `complexPiPresheaf Hb I` is
  level-trivial (hypothesis `hF : IsLevelTrivial (complexPiPresheaf Hb I)`, needed to form its
  tower `towerAction`). If every `μ U` is injective and every summand vector `lof χ n` is in the
  image of some `μ U`, the tower of `complexPiPresheaf Hb I` is isomorphic, as a representation
  of `G(A_f)`, to `⨁_{(j, χ) ∈ I × X} N_χ` with `τ_χ` on the summand `(j, χ)`.
