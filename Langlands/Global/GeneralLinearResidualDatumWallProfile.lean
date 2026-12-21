import Langlands.Global.GeneralLinearResidualDatumOrderedRegular

/-! # Ordered real profiles for a single residue -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {j h k : Fin b} {p : ℝ}

/-- An endpoint directed away from a nonempty part of the array. -/
def IsInteriorWallEnd (j h k : Fin b) (p : ℝ) : Prop :=
  (k = j ∧ p = 1 ∧ ∃ i, i < j) ∨ (k = h ∧ p = -1 ∧ ∃ i, h < i)

namespace HeightIntervalChart
variable {B : HeightIntervalChart b}

private theorem same_interval {a l : Fin b} (hB : B.realSlots 0 = doubleOffsets j h)
    (he : (B.slots a).1 = (B.slots l).1) (ha : a ≠ j) (ha' : a ≠ h) : a = l := by
  have hd : (doubleOffsets j h l) = ((B.slots a).2.val : ℝ) - (B.slots l).2.val := by
    have hz := congrFun hB a
    rw [show doubleOffsets j h a = 0 by simp [doubleOffsets, ha, ha']] at hz
    rw [← hB]
    unfold realSlots at hz ⊢
    rw [congrArg (B.realTop 0) he] at hz
    linarith
  have hv : (B.slots a).2.val = (B.slots l).2.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hle : ((B.slots a).2.val : ℝ) + 1 ≤ (B.slots l).2.val := by exact_mod_cast hlt
      unfold doubleOffsets at hd
      split_ifs at hd <;> linarith
    · have hle : ((B.slots l).2.val : ℝ) + 1 ≤ (B.slots a).2.val := by exact_mod_cast hlt
      unfold doubleOffsets at hd
      split_ifs at hd <;> linarith
  apply B.slots.injective
  generalize B.slots a = x at he hv ⊢
  generalize B.slots l = y at he hv ⊢
  obtain ⟨i,t⟩ := x
  obtain ⟨r,u⟩ := y
  change i = r at he
  subst r
  rw [show t = u from Fin.ext hv]

private theorem profile_of_offsets (hB : B.realSlots 0 = doubleOffsets j h)
    (z : Fin b → ℝ) (hz : z j = z h)
    (hlo : ∀ a, -1 ≤ p * z a)
    (hhi : ∃ a, (∑ i, ((B.m i * B.d i : ℕ) : ℝ)) * 2 + 1 ≤ p * z a) :
    ∃ (x : B.Centre) (c : ℝ), 1 ≤ p * c ∧
      ∀ a, B.realSlots x a = doubleOffsets j h a + z a - c := by
  let l (i : Fin B.k) := B.slots.symm ⟨i, ⟨0, B.hm i⟩⟩
  let u (i : Fin B.k) := z (l i)
  have hu (a) : u (B.slots a).1 = z a := by
    let a' := l (B.slots a).1
    have he : (B.slots a').1 = (B.slots a).1 := by simp [a', l]
    change z a' = z a
    by_cases ha : a' = a
    · rw [ha]
    have h₁ : a' = j ∨ a' = h := by
      by_contra! hn
      exact ha (same_interval hB he hn.1 hn.2)
    have h₂ : a = j ∨ a = h := by
      by_contra! hn
      exact ha (same_interval hB he.symm hn.1 hn.2).symm
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁, h₂] <;> simp [hz]
  let w (i : Fin B.k) := ((B.m i * B.d i : ℕ) : ℝ)
  let c := (∑ i, w i * u i) / ∑ i, w i
  refine ⟨B.centreOfHeights u, c, ?_, fun a => ?_⟩
  · obtain ⟨a, ha⟩ := hhi
    let t := (B.slots a).1
    have hw (i) : 1 ≤ w i := by
      unfold w
      exact_mod_cast (show 1 ≤ B.m i * B.d i from Nat.mul_pos (B.hm i) (B.hd i))
    have ht : (∑ i, w i) * 2 + 1 ≤ p * u t := by unfold t; rw [hu]; exact ha
    have hpos : 0 < ∑ i, w i := B.centreWeight_pos
    have h₀ : 2 * (∑ i, w i) ≤ ∑ i, w i * (p * u i + 1) := by
      apply le_trans _ (Finset.single_le_sum (f := fun i => w i * (p * u i + 1)) (fun i _ =>
        mul_nonneg (zero_le_one.trans (hw i)) (by unfold u; linarith [hlo (l i)])) (Finset.mem_univ t))
      apply le_trans _ (le_mul_of_one_le_left (by linarith : 0 ≤ p * u t + 1) (hw t))
      linarith
    simp only [mul_add, mul_one, Finset.sum_add_distrib] at h₀
    unfold c
    rw [← mul_div_assoc, le_div_iff₀ hpos, one_mul, Finset.mul_sum]
    simp_rw [mul_left_comm p]
    linarith
  · rw [← hB]
    simp only [realSlots, realTop, centreOfHeights, hu, Submodule.coe_zero, Pi.zero_apply]
    unfold c w
    ring

end HeightIntervalChart

/-- On a single doubleton plane one can keep the signed gap from a chosen
interior end at most one while moving that end across zero. -/
theorem IsInteriorWallEnd.profile {B : HeightIntervalChart b}
    (H : IsInteriorWallEnd j h k p) (hj : j < h) (hB : B.realSlots 0 = doubleOffsets j h) :
    ∃ x : B.Centre, Antitone (B.realSlots x) ∧ p * B.realSlots x k ≤ 0 ∧
      ∀ i, p * (B.realSlots x k - B.realSlots x i) ≤ 1 := by
  let M := (∑ i, ((B.m i * B.d i : ℕ) : ℝ)) * 2 + 1
  have hM : 1 ≤ M := by unfold M; exact le_add_of_nonneg_left (by positivity)
  rcases H with ⟨hk, rfl, l, hl⟩ | ⟨hk, rfl, l, hl⟩ <;> subst k
  · let z (i : Fin b) := if i < j then M else if h < i then -(1 / 2 : ℝ) else 0
    obtain ⟨x,c,hc,hx⟩ := HeightIntervalChart.profile_of_offsets (p := 1) hB z
      (by simp [z, hj.not_gt]) (fun i => by unfold z; split_ifs <;> linarith)
      ⟨l, by simp [z, hl, M]⟩
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i a hia
      rw [hx, hx]
      unfold doubleOffsets z
      split_ifs <;> first | omega | linarith
    · rw [hx]
      norm_num [doubleOffsets, z, hj.not_gt]
      linarith
    · intro i
      rw [hx, hx]
      simp only [doubleOffsets, z, ↓reduceIte, lt_self_iff_false, hj.not_gt]
      split_ifs <;> first | omega | linarith
  · let z (i : Fin b) := if h < i then -M else if i < j then (1 / 2 : ℝ) else 0
    obtain ⟨x,c,hc,hx⟩ := HeightIntervalChart.profile_of_offsets (p := -1) hB z
      (by simp [z, hj.not_gt]) (fun i => by unfold z; split_ifs <;> linarith)
      ⟨l, by simp [z, hl, M]⟩
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i a hia
      rw [hx, hx]
      unfold doubleOffsets z
      split_ifs <;> first | omega | linarith
    · rw [hx]
      norm_num [doubleOffsets, z, hj.not_gt, hj.ne']
      linarith
    · intro i
      rw [hx, hx]
      simp only [doubleOffsets, z, ↓reduceIte, lt_self_iff_false, hj.not_gt, hj.ne']
      split_ifs <;> first | omega | linarith
end Langlands.Global.GeneralLinearResidual
