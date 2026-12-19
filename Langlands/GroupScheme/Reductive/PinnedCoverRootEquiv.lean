import Langlands.GroupScheme.Reductive.PinnedCoverModel

/-! # Equivalences of root data lifted to simply connected root data -/

noncomputable section

universe u

open Module Function Set Submodule

namespace Langlands.LinearAlgebra.SimplyConnectedRootDatum

variable {ι ι₂ X Y X₂ Y₂ : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X₂]
  [AddCommGroup Y₂] [Finite ι] [Finite ι₂] {P : RootDatum ι X Y} {Q : RootDatum ι₂ X₂ Y₂}

omit [Finite ι] [Finite ι₂] in
/-- The coweight map of an equivalence of root data carries the coroot lattice of the target
onto the coroot lattice of the source. -/
theorem map_corootSpan (θ : RootPairing.Equiv P Q) :
    (Q.corootSpan ℤ).map θ.toHom.coweightMap = P.corootSpan ℤ := by
  rw [Submodule.map_span, ← Set.range_comp, θ.toHom.coroot_coweightMap,
    θ.toHom.indexEquiv.symm.surjective.range_comp]

omit [Finite ι] [Finite ι₂] in
/-- The coweight map of an equivalence of root data, restricted to the coroot lattices. -/
def corootSpanMap (θ : RootPairing.Equiv P Q) : Q.corootSpan ℤ →ₗ[ℤ] P.corootSpan ℤ :=
  θ.toHom.coweightMap.restrict (fun _ hy => by
    rw [← map_corootSpan θ]
    exact Submodule.mem_map_of_mem hy)

omit [Finite ι] [Finite ι₂] in
@[simp]
theorem corootSpanMap_apply (θ : RootPairing.Equiv P Q) (y : Q.corootSpan ℤ) :
    (corootSpanMap θ y : Y) = θ.toHom.coweightMap y := rfl

omit [Finite ι] [Finite ι₂] in
theorem bijective_corootSpanMap (θ : RootPairing.Equiv P Q) : Bijective (corootSpanMap θ) := by
  refine ⟨fun y z h => Subtype.ext (θ.bijective_coweightMap.injective (congrArg Subtype.val h)),
    ?_⟩
  rintro ⟨y, hy⟩
  rw [← map_corootSpan θ] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨⟨z, hz⟩, rfl⟩

/-- An equivalence of root data `P ≃ Q` induces an equivalence of their simply connected root
data: on coweights it is the restriction of the coweight map to the coroot lattices, and on
weights the dual of that restriction. -/
def mapEquiv (θ : RootPairing.Equiv P Q) : RootPairing.Equiv (rootDatum P) (rootDatum Q) where
  weightMap := (corootSpanMap θ).dualMap
  coweightMap := corootSpanMap θ
  indexEquiv := θ.indexEquiv
  weight_coweight_transpose := by
    ext y x
    rfl
  root_weightMap := by
    funext i
    apply LinearMap.ext
    intro y
    change P.toLinearMap (P.root i) (θ.toHom.coweightMap y) =
      Q.toLinearMap (Q.root (θ.toHom.indexEquiv i)) y
    rw [← RootPairing.Hom.root_weightMap_apply P Q i θ.toHom]
    exact (θ.toLinearMap_weightEquiv (P.root i) (y : Y₂)).symm
  coroot_coweightMap := by
    funext j
    apply Subtype.ext
    exact RootPairing.Hom.coroot_coweightMap_apply P Q j θ.toHom
  bijective_weightMap :=
    (LinearEquiv.ofBijective _ (bijective_corootSpanMap θ)).dualMap.bijective
  bijective_coweightMap := bijective_corootSpanMap θ

@[simp]
theorem mapEquiv_indexEquiv (θ : RootPairing.Equiv P Q) :
    (mapEquiv θ).indexEquiv = θ.indexEquiv := rfl

/-- `mapEquiv θ` is compatible with restriction of characters to the coroot lattices. -/
theorem mapEquiv_weightMap (θ : RootPairing.Equiv P Q) (x : X) :
    (mapEquiv θ).weightMap (weightMap P x) = weightMap Q (θ.weightMap x) := by
  apply LinearMap.ext
  intro y
  change P.toLinearMap x (θ.toHom.coweightMap y) = Q.toLinearMap (θ.toHom.weightMap x) y
  exact (θ.toLinearMap_weightEquiv x (y : Y₂)).symm

end Langlands.LinearAlgebra.SimplyConnectedRootDatum

namespace Langlands.GroupScheme.AffinePinnedModel

open Langlands.LinearAlgebra

private theorem mem_image_equiv {α β : Type*} [DecidableEq β] (s : Finset α) (e : α ≃ β)
    (b : β) : b ∈ s.image e ↔ e.symm b ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨_, h, e.apply_symm_apply b⟩

/-- **Equivalences of pinned root data lift to the simply connected cover models.** Let `M`
and `N` be pinned affine models whose coroots span sublattices of finite index, and let
`θ : N.rootDatum ≃ M.rootDatum` be an equivalence of root data matching the chosen bases.
Then there is an equivalence `θ'` of the root data of the simply connected cover models which
matches their bases and is compatible with `θ` on the weight maps
`scCoverWeightMap : X^*(T) → X^*(T_sc)`. -/
theorem exists_scCover_rootEquiv (M N : AffinePinnedModel.{u})
    (hfinM : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ))
    (hfinN : Finite ((N.coordinates → ℤ) ⧸ N.rootDatum.corootSpan ℤ))
    (θ : RootPairing.Equiv N.rootDatum M.rootDatum)
    (hθ : ∀ s : N.rootIndex, s ∈ N.basis.support ↔ θ.indexEquiv s ∈ M.basis.support) :
    ∃ θ' : RootPairing.Equiv N.scCover.rootDatum M.scCover.rootDatum,
      (∀ s : N.scCover.rootIndex,
        s ∈ N.scCover.basis.support ↔ θ'.indexEquiv s ∈ M.scCover.basis.support) ∧
      ∀ m : N.coordinates → ℤ,
        θ'.weightMap (N.scCoverWeightMap m) = M.scCoverWeightMap (θ.weightMap m) := by
  classical
  refine ⟨M.scCoverEquiv.comp ((SimplyConnectedRootDatum.mapEquiv θ).comp
    (RootPairing.Equiv.symm _ _ N.scCoverEquiv)), fun s => ?_, fun m => ?_⟩
  · rw [M.scCover_basis_support hfinM, N.scCover_basis_support hfinN]
    refine (mem_image_equiv _ _ _).trans (Iff.trans ?_ (mem_image_equiv _ _ _).symm)
    change _ ↔ M.scCoverEquiv.indexEquiv.symm (M.scCoverEquiv.indexEquiv
      (θ.indexEquiv (N.scCoverEquiv.indexEquiv.symm s))) ∈ _
    rw [Equiv.symm_apply_apply]
    exact hθ _
  · change M.scCoverEquiv.toHom.weightMap ((SimplyConnectedRootDatum.mapEquiv θ).toHom.weightMap
        (N.scCoverEquiv.weightEquiv.symm (N.scCoverEquiv.toHom.weightMap
          (SimplyConnectedRootDatum.weightMap N.rootDatum m)))) =
      M.scCoverEquiv.toHom.weightMap
        (SimplyConnectedRootDatum.weightMap M.rootDatum (θ.toHom.weightMap m))
    rw [RootPairing.Equiv.weightEquiv_symm_weightMap, SimplyConnectedRootDatum.mapEquiv_weightMap]

end Langlands.GroupScheme.AffinePinnedModel
