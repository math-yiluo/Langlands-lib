import Langlands.Global.GeneralLinearResidualDatumWeylIndex

/-! # The matching Weyl index of a block permutation -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Aubert.General.RationalPointFamily (schemeWeylCharacterAction schemeWeylCharacterAction_mk)
open Langlands.Geometric (blockIndex_index)
open Langlands.GeneralLinear (BlockShape)
open GeneralLinearStandardFamily (family blockIndex)

section Block
variable {n : ℕ} (B : BlockShape n) (τ : Equiv.Perm (Fin B.length))
local notation "T" => B.permute τ
local notation "p" => Equiv.symm (B.blockPermutation τ)

private theorem internalEdge_pullback (x y : Fin n) (h : y.val = x.val + 1)
    (he : Geometric.blockIndex T x = Geometric.blockIndex T y) :
    (p y).val = (p x).val + 1 ∧ Geometric.blockIndex B (p x) = Geometric.blockIndex B (p y) := by
  obtain ⟨i, a, rfl⟩ := exists_eq_index T x
  obtain ⟨j, b, rfl⟩ := exists_eq_index T y
  rw [blockIndex_index, blockIndex_index] at he
  subst j
  rw [BlockShape.blockPermutation_symm_index, BlockShape.blockPermutation_symm_index,
    blockIndex_index, blockIndex_index]
  refine ⟨?_, rfl⟩
  have offset (D : BlockShape n) (k : Fin D.length) (a : Fin (D.size k)) :
      (D.index k a).val = (∑ j : Fin k.val, D.size (Fin.castLE k.isLt.le j)) + a.val := by
    change (Fin.cast D.sum_eq (finSigmaFinEquiv ⟨k, a⟩)).val = _
    rw [Fin.val_cast, finSigmaFinEquiv_apply]
  rw [offset, offset, add_assoc] at h ⊢
  exact congrArg (_ + ·) (Nat.add_left_cancel h)

private theorem internalSimpleRoot_pullback (i : Fin (n - 1)) (hi : i ∈ (T).uncuts) :
    ∃ j ∈ B.uncuts, p (adjacentRootPair i).val.1 = (adjacentRootPair j).val.1 ∧
      p (adjacentRootPair i).val.2 = (adjacentRootPair j).val.2 := by
  obtain ⟨hx, hy⟩ := internalEdge_pullback B τ _ _ rfl
    ((blockIndex_adjacent_eq_iff T i).mpr (((T).mem_uncuts_iff i).mp hi))
  let j : Fin (n - 1) := ⟨(p (adjacentRootPair i).val.1).val, by omega⟩
  have h₁ : p (adjacentRootPair i).val.1 = (adjacentRootPair j).val.1 := Fin.ext rfl
  have h₂ : p (adjacentRootPair i).val.2 = (adjacentRootPair j).val.2 := Fin.ext hx
  rw [h₁, h₂] at hy
  exact ⟨j, (B.mem_uncuts_iff j).mpr ((blockIndex_adjacent_eq_iff B j).mp hy), h₁, h₂⟩

variable (F : Type) [Field F] [NumberField F]
local notation "fam" => family F n
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

omit [NumberField F] in
theorem datumBlockNormalizer_matches :
    schemeWeylCharacterAction (fam).i
        ((QuotientGroup.mk (datumBlockNormalizer B F τ) : relativeWeylGroup (fam).i)⁻¹) ''
        blockSimpleRoots F T = blockSimpleRoots F B := by
  have hact : schemeWeylCharacterAction (fam).i
      ((QuotientGroup.mk (datumBlockNormalizer B F τ) : relativeWeylGroup (fam).i)⁻¹) =
      permutationAction (Fin n) F p := by
    rw [map_inv, schemeWeylCharacterAction_mk]
    change (weylAction (diagonalTorus (Fin n) (CommRingCat.of F))
      (permNormalizer F (B.blockPermutation τ)))⁻¹ = _
    rw [weylAction_permNormalizer]
    exact (map_inv (permutationAction (Fin n) F) (B.blockPermutation τ)).symm
  rw [hact]
  change permutationAction (Fin n) F p '' blockSimpleRoots F T = blockSimpleRoots F B
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨j, hj, h₁, h₂⟩ := internalSimpleRoot_pullback B τ i hi
    refine ⟨j, hj, ?_⟩
    apply (characterCoordEquiv (Fin n) F).injective
    funext k
    rw [characterCoordEquiv_permutationAction]
    simp only [characterCoordEquiv_simpleRootCharacter, rootCoord, Pi.sub_apply,
      Pi.single_apply, ← h₁, ← h₂]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  · simp only [blockSimpleRoots, Set.ncard_image_of_injective _
      (permutationAction (Fin n) F p).injective, Set.ncard_image_of_injective _
      (simpleRootCharacter_injective F), Set.ncard_coe_finset, BlockShape.uncuts_card,
      BlockShape.permute_length, le_refl]
  · exact B.uncuts.finite_toSet.image (simpleRootCharacter F)

/-- The self-matching index of a block ordering that preserves the sizes. -/
def datumMatchingIndex (hτ : ∀ j, B.size (τ j) = B.size j) :
    (fam).LeviMatchingWeylIndex (blockIndex F n B) (blockIndex F n B) :=
  ⟨QuotientGroup.mk (datumBlockNormalizer B F τ), by
    have he : B.permute τ = B := by
      cases B
      unfold BlockShape.permute
      congr 1
      exact funext hτ
    have hm := datumBlockNormalizer_matches B τ F
    rw [he] at hm
    exact hm⟩
end Block

end Langlands.Global.GeneralLinearResidual
