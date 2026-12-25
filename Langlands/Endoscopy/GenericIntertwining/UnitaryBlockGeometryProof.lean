import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockGeometry
import Langlands.Endoscopy.Classical.TitsUnitaryProof
import Langlands.Endoscopy.Classical.SplitBCLeviProof

/-! # Reading the split centre of a unitary group in cut coordinates -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight CentralBlocks
open SplitBC (Family size Index cutLabel blockPos middlePos cutLabel_isSelfDual)
open SplitBC.LeviBlocks Unitary
open EvenOrthogonal (Cuts)
open scoped Classical

namespace UnitaryBlocks

variable {b : Family} {n : ℕ} {c : Cuts n}

private theorem level_mem (b : Family) (c : Cuts n) :
    (level b c).level ∈ (level b c).splitCenter := by
  refine (splitCenter_iff _).mpr ⟨fun i => ?_,fun i j h => congrArg Neg.neg h⟩
  simp [level,cutLabel_isSelfDual c i]

theorem coord_label (i j : Index b n) :
    coord (level b c) i = coord (level b c) j ↔ cutLabel b c i = cutLabel b c j := by
  constructor
  · intro he
    exact neg_injective (congrFun he ⟨_,level_mem b c⟩)
  · intro he
    funext y
    exact ((splitCenter_iff y.val).mp y.property).2 i j he

theorem coord_rev (i : Index b n) : coord (level b c) i.rev = -coord (level b c) i := by
  funext y
  exact ((splitCenter_iff y.val).mp y.property).1 i

theorem coord_zero (i : Index b n) : coord (level b c) i = 0 ↔ cutLabel b c i = 0 := by
  constructor
  · intro he
    exact neg_eq_zero.mp (congrFun he ⟨_,level_mem b c⟩)
  · intro he
    have h : coord (level b c) i.rev = coord (level b c) i :=
      (coord_label _ _).mpr (by rw [cutLabel_isSelfDual c,he,neg_zero])
    rw [coord_rev] at h
    funext y
    have hv : -coord (level b c) i y = coord (level b c) i y := congrFun h y
    exact show coord (level b c) i y = 0 by omega

theorem weight_rev (i : Index b n) :
    restrict (level b c) (axis i.rev) = -restrict (level b c) (axis i) := by
  funext y
  simp only [restrict,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.neg_apply,axis,
    single_dotProduct,one_mul]
  split
  · rename_i hy; exact ((splitCenter_iff y).mp hy).1 i
  · exact (neg_zero).symm

theorem weight_label (i j : Index b n) :
    restrict (level b c) (axis i) = restrict (level b c) (axis j) ↔
      cutLabel b c i = cutLabel b c j := by
  constructor
  · intro he
    have h := congrFun he (level b c).level
    simp only [restrict,AddMonoidHom.coe_mk,ZeroHom.coe_mk,level_mem,↓reduceIte,
      axis,single_dotProduct,one_mul] at h
    exact neg_injective h
  · intro he
    funext y
    simp only [restrict,AddMonoidHom.coe_mk,ZeroHom.coe_mk,axis,single_dotProduct,one_mul]
    split
    · rename_i hy; exact ((splitCenter_iff y).mp hy).2 i j he
    · rfl

theorem weight_zero (i : Index b n) :
    restrict (level b c) (axis i) = 0 ↔ cutLabel b c i = 0 := by
  constructor
  · intro he
    have h := congrFun he (level b c).level
    simp only [restrict,AddMonoidHom.coe_mk,ZeroHom.coe_mk,level_mem,↓reduceIte,
      axis,single_dotProduct,one_mul,Pi.zero_apply] at h
    exact neg_eq_zero.mp h
  · intro he
    funext y
    simp only [restrict,AddMonoidHom.coe_mk,ZeroHom.coe_mk,axis,single_dotProduct,one_mul,Pi.zero_apply]
    split
    · rename_i hy; exact congrFun ((coord_zero i).mpr he) ⟨y,hy⟩
    · rfl

theorem block_rev (i : Index b n) : block (level b c) i.rev = -block (level b c) i := by
  funext j
  simp only [block,coord_rev,neg_neg,Pi.neg_apply,neg_sub]

private theorem sum_block (k : c.ends) (j : Index b n) :
    (∑ i, axis (blockPos b c k i)) j = if cutLabel b c j = key c k then 1 else 0 := by
  rw [Finset.sum_apply]
  by_cases hj : cutLabel b c j = key c k
  · rw [ite_eq_left hj]
    obtain ⟨i,rfl⟩ := exists_blockPos_of_cutLabel c hj
    rw [Finset.sum_eq_single i]
    · simp [axis]
    · intro l _ hne
      have h : blockPos b c k i ≠ blockPos b c k l := (blockPos_injective' c k).ne hne.symm
      simp [axis,h]
    · simp
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i _
    have hi : j ≠ blockPos b c k i := fun h => hj (h ▸ cutLabel_blockPos c k i)
    simp [axis,hi]

theorem block_sum (k : c.ends) (i : Fin (c.width k)) :
    block (level b c) (blockPos b c k i) =
      ∑ j, (axis (blockPos b c k j) - axis (blockPos b c k j).rev) := by
  rw [Finset.sum_sub_distrib]
  funext j
  have hr : (∑ l, axis (blockPos b c k l).rev) j = (∑ l, axis (blockPos b c k l)) j.rev := by
    rw [Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by simp [axis,Pi.single_apply,Fin.rev_eq_iff]
  rw [Pi.sub_apply,hr,sum_block,sum_block,block,← coord_rev,coord_label,coord_label,
    cutLabel_blockPos,cutLabel_rev_blockPos,cutLabel_isSelfDual c]
  simp only [neg_eq_iff_eq_neg]
  split_ifs <;> rfl

private theorem fiber_of_positions {r : ℕ} {L : Levi .linear r} {χ : Weight r}
    {I : Type} (f : I → Fin r) (hf : Function.Injective f)
    (h : ∀ j, restrict L (axis (f j)) = χ)
    (hs : ∀ i, restrict L (axis i) = χ → ∃ j, f j = i) :
    ∃ e : I ≃ ↥(fiber L χ), ∀ j, (e j).val = f j := by
  let g : I → ↥(fiber L χ) := fun j => ⟨f j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => hf (congrArg Subtype.val hij),fun i => ?_⟩
    obtain ⟨j,hj⟩ := hs i.val (Finset.mem_filter.mp i.property).2
    exact ⟨j,Subtype.ext hj⟩
  exact ⟨Equiv.ofBijective g hg,fun _ => rfl⟩

end UnitaryBlocks

open UnitaryBlocks in
theorem unitaryBlockGeometry : UnitaryBlockGeometryStatement := by
  intro b n c
  refine ⟨fun i => ⟨weight_rev i,block_rev i,weight_zero i,coord_zero i,
    fun j => ⟨weight_label i j,coord_label i j⟩⟩,?_,?_⟩
  · intro k i
    refine ⟨?_,?_,block_sum k i⟩
    · simp only [restrict,AddMonoidHom.coe_mk,ZeroHom.coe_mk,level_mem,↓reduceIte,
        axis,single_dotProduct,one_mul]
      change 0 < -cutLabel b c (blockPos b c k i)
      rw [cutLabel_blockPos]
      exact neg_pos.mpr (key_neg c k.property)
    · apply fiber_of_positions _ (blockPos_injective' c k)
      · intro j; rw [weight_label,cutLabel_blockPos,cutLabel_blockPos]
      · intro j hj
        rw [weight_label,cutLabel_blockPos] at hj
        exact exists_blockPos_of_cutLabel c hj
  · apply fiber_of_positions _ (middlePos_injective c)
    · intro j; rw [weight_zero,cutLabel_middlePos]
    · intro j hj
      exact exists_middlePos_of_cutLabel c ((weight_zero j).mp hj)

end Langlands.Endoscopy.GenericIntertwining
