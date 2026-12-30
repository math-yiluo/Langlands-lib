import Langlands.Endoscopy.Weighted.LeviRootDiagram
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Coroot sums for a nonzero restriction to a Levi flat -/

noncomputable section
open Classical
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open GMFamily

namespace LeviRootCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {U : Submodule ℝ E} {a b : E}

/-- Roots of a given length above the same restricted root. -/
def lengthFiber (R : Finset E) (U : Submodule ℝ E) (a : E) : Finset E :=
  R.filter fun b => restrictedRoot U b = restrictedRoot U a ∧ ‖b‖ = ‖a‖

/-- Sum of the ambient coroots of the equal-length fiber. -/
def corootSum (R : Finset E) (U : Submodule ℝ E) (a : E) : E :=
  (2 / ‖a‖ ^ 2 : ℝ) • ∑ b ∈ lengthFiber R U a, b

theorem card_lengthFiber (hR : IsRootSet R) (ha : restrictedRoot U a ≠ 0) :
    2 * (lengthFiber R U a).card ≤ R.card := by
  let B := lengthFiber R U a
  have hd : Disjoint B (B.image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have he := (Finset.mem_filter.mp hx).2.1
    rw [show restrictedRoot U (-y) = -restrictedRoot U y from map_neg _ _,
      (Finset.mem_filter.mp hy).2.1] at he
    apply ha
    have hz : (2 : ℝ) • restrictedRoot U a = 0 := by
      simpa only [two_smul, he] using neg_add_cancel (restrictedRoot U a)
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  have hs : B ∪ B.image Neg.neg ⊆ R := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact neg_mem_rootSet hR (Finset.mem_filter.mp hy).1
  have h := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective] at h
  rwa [two_mul]

omit [FiniteDimensional ℝ E] in
private theorem reflect_eq (r x : E) : (ℝ ∙ r)ᗮ.reflection x = x - (2 * ⟪x, r⟫ / ⟪r, r⟫) • r := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub,
    real_inner_self_eq_norm_sq, real_inner_comm r x, mul_div_assoc, mul_smul, two_smul, two_smul]
  rfl

theorem sum_mem (hR : IsRootSet R) (hU : IsLeviSpace R U) (a : E) :
    (∑ b ∈ lengthFiber R U a, b) ∈ U := by
  obtain ⟨p, hp⟩ := hU
  apply (show ∀ y, y ∈ leviSpaceOf R p → y ∈ U from fun y hy => hp.symm ▸ hy)
  apply mem_leviSpaceOf_iff.mpr
  intro r hr hrp
  have hr0 := restrictedRoot_eq_zero_of_pairing_eq_zero hp hr hrp
  let s := (ℝ ∙ r)ᗮ.reflection
  have hmaps : ∀ x ∈ lengthFiber R U a, s x ∈ lengthFiber R U a := by
    intro x hx
    obtain ⟨hx, he, hn⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_, ?_, (s.norm_map x).trans hn⟩
    · rw [show s x = _ from reflect_eq r x]
      exact hR.2.1 r hr x hx
    · rw [show s x = _ from reflect_eq r x, restrictedRoot, map_sub, map_smul]
      change restrictedRoot U x - _ • restrictedRoot U r = _
      rwa [hr0, smul_zero, sub_zero]
  have hf : s (∑ b ∈ lengthFiber R U a, b) = ∑ b ∈ lengthFiber R U a, b := by
    rw [map_sum]
    exact Finset.sum_nbij' s s hmaps hmaps (fun x _ => Submodule.reflection_reflection _ x)
      (fun x _ => Submodule.reflection_reflection _ x) (fun _ _ => rfl)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((Submodule.reflection_eq_self_iff _).mp hf)

theorem corootSum_eq (hR : IsRootSet R) (hU : IsLeviSpace R U) (a : E) :
    corootSum R U a = (2 / ‖a‖ ^ 2 : ℝ) •
      ((lengthFiber R U a).card : ℝ) • (restrictedRoot U a : E) := by
  unfold corootSum
  congr 1
  rw [← U.starProjection_eq_self_iff.mpr (sum_mem hR hU a), map_sum]
  calc
    _ = ∑ _b ∈ lengthFiber R U a, (restrictedRoot U a : E) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact congrArg Subtype.val (Finset.mem_filter.mp hb).2.1
    _ = _ := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]

theorem inner_corootSum (hR : IsRootSet R) (hU : IsLeviSpace R U) (a : E) (hb : b ∈ R) :
    ∃ n : ℤ, ⟪(restrictedRoot U b : E), corootSum R U a⟫ = n := by
  have hm : corootSum R U a ∈ U := U.smul_mem _ (sum_mem hR hU a)
  rw [inner_restrictedRoot hm, corootSum, real_inner_smul_right, inner_sum, Finset.mul_sum]
  have hi (x : E) (hx : x ∈ lengthFiber R U a) : ∃ n : ℤ,
      2 / ‖a‖ ^ 2 * ⟪b, x⟫ = n := by
    obtain ⟨hx, _, hn⟩ := Finset.mem_filter.mp hx
    obtain ⟨n, he⟩ := hR.2.2 x hx b hb
    rw [real_inner_self_eq_norm_sq, hn] at he
    exact ⟨n, by rw [← he]; ring⟩
  choose! n hn using hi
  exact ⟨∑ x ∈ lengthFiber R U a, n x, by rw [Int.cast_sum]; exact Finset.sum_congr rfl hn⟩

theorem inner_corootSum_bounds (hR : IsRootSet R) (hU : IsLeviSpace R U) (ha : a ∈ R)
    (hn : restrictedRoot U a ≠ 0) :
    0 < ⟪(restrictedRoot U a : E), corootSum R U a⟫ ∧
    ⟪(restrictedRoot U a : E), corootSum R U a⟫ ≤ R.card := by
  have ha0 : a ≠ 0 := fun he => hR.1 (he ▸ ha)
  have hc : 0 < (lengthFiber R U a).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl, rfl⟩⟩
  have hpos := norm_pos_iff.mpr ha0
  have hpos' : 0 < ‖(restrictedRoot U a : E)‖ := norm_pos_iff.mpr (by simpa using hn)
  have hle : ‖(restrictedRoot U a : E)‖ ≤ ‖a‖ := U.norm_orthogonalProjectionOnto_apply_le _
  rw [corootSum_eq hR hU, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  constructor
  · positivity
  calc
    _ ≤ 2 / ‖a‖ ^ 2 * ((lengthFiber R U a).card * ‖a‖ ^ 2) := by gcongr
    _ = 2 * (lengthFiber R U a).card := by field_simp
    _ ≤ _ := by exact_mod_cast card_lengthFiber hR hn

variable {ι I : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι] [OrderTop ι]
  {D : LeviSpaces ι E} (C : LeviRootCoordinates D I)

/-- Every nonzero restricted character admits a dual vector integral on the
entire row, with positive value bounded by the number of ambient roots. -/
theorem exists_integral_vector {α : I → ℤ} (hα : α ∈ C.characters) :
    ∃ u : E, (∀ β ∈ C.characters, ∃ n : ℤ, ⟪C.vec β, u⟫ = n) ∧
      0 < ⟪C.vec α, u⟫ ∧ ⟪C.vec α, u⟫ ≤ C.row.R.card := by
  obtain ⟨hne, him⟩ := Finset.mem_erase.mp hα
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp him
  have hn : restrictedRoot (D.flat ⊥) a ≠ 0 := by
    intro hz
    have he := C.restrict a ha
    rw [hz, Submodule.coe_zero, ← C.vector.map_zero] at he
    apply hne
    funext i
    simpa using congrFun (C.faithful he) i
  refine ⟨corootSum C.row.R (D.flat ⊥) a, ?_, ?_⟩
  · intro β hβ
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hβ).2
    rw [vec, C.restrict b hb]
    exact inner_corootSum C.row.root C.row.levi a hb
  · rw [vec, C.restrict a ha]
    exact inner_corootSum_bounds C.row.root C.row.levi ha hn

end LeviRootCoordinates
end Langlands.Endoscopy.Weighted
