import Langlands.Analysis.CoefficientJetMaps
import Langlands.Representation.Archimedean.HigherJetClosedRange

/-! # Multiplication by the parameter on finite coefficient jets -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis.CoefficientJetMaps

open Langlands.Archimedean.HigherJetClosedRange

universe u v

variable {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {F : Type v} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

private def monomial (k : ℕ) (d : ℕ) : E →L[ℂ] E :=
  if d = k then ContinuousLinearMap.id ℂ E else 0

private theorem jetMap_monomial_id (m k : ℕ) [ContinuousAdd E] :
    jetMap m (monomial (E := E) k) = shift m k := by
  ext x : 1
  funext i
  rw [show monomial (E := E) k = (fun d => if d = k then ContinuousLinearMap.id ℂ E else 0) from rfl,
    jetMap_monomial_apply]
  by_cases hi : k ≤ i.val
  · rw [dite_eq_left hi, shift_apply_of_le x i hi, ContinuousLinearMap.id_apply]
  · rw [dite_eq_right hi, shift_apply_of_lt x i (Nat.lt_of_not_ge hi)]

variable [ContinuousAdd E] [ContinuousAdd F]

/-- Parameter multiplication commutes with every truncated coefficient operator. -/
def CoefficientJetShiftStatement
    {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] {F : Type v} [AddCommGroup F]
    [Module ℂ F] [TopologicalSpace F] [ContinuousAdd E] [ContinuousAdd F] (T : ℕ → E →L[ℂ] F) : Prop :=
  ∀ m k, (jetMap m T).comp (shift m k) = (shift m k).comp (jetMap m T)

set_option maxHeartbeats 450000 in
theorem coefficientJetShift (T : ℕ → E →L[ℂ] F) : CoefficientJetShiftStatement T := by
  intro m k
  rw [← jetMap_monomial_id (E := E), ← jetMap_monomial_id (E := F)]
  let U (d : ℕ) := if k ≤ d then T (d - k) else 0
  trans jetMap m U
  · apply coefficientJetComposition
    intro d x
    by_cases hkd : k ≤ d
    · rw [Finset.sum_eq_single k]
      · simp [monomial, U, hkd]
      · intro a _ ha
        simp [monomial, ha]
      · exact fun hk => (hk (Finset.mem_range.mpr (by omega))).elim
    · rw [show U d x = 0 by simp [U, hkd]]
      apply Finset.sum_eq_zero
      intro a ha
      have hne : a ≠ k := by have h := Finset.mem_range.mp ha; omega
      simp [monomial, hne]
  · symm
    apply coefficientJetComposition
    intro d x
    by_cases hkd : k ≤ d
    · rw [Finset.sum_eq_single (d - k)]
      · have h : d - (d - k) = k := by omega
        simp [monomial, U, hkd, h]
      · intro a ha hne
        have h : a ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        have hne' : d - a ≠ k := by omega
        simp [monomial, hne']
      · exact fun hk => (hk (Finset.mem_range.mpr (by omega))).elim
    · rw [show U d x = 0 by simp [U, hkd]]
      apply Finset.sum_eq_zero
      intro a _
      have hne : d - a ≠ k := by omega
      simp [monomial, hne]

omit [ContinuousAdd E] in
/-- Composing parameter multiplications adds their degrees. -/
theorem shift_comp_shift (m k l : ℕ) :
    (shift (E := E) m k).comp (shift m l) = shift m (k + l) := by
  ext x : 1
  funext i
  change shift m k (shift m l x) i = shift m (k + l) x i
  by_cases hk : k ≤ i.val
  · rw [shift_apply_of_le _ i hk]
    let j : Fin m := ⟨i.val - k, by omega⟩
    change shift m l x j = _
    by_cases hl : l ≤ j.val
    · have hij : k + l ≤ i.val := by dsimp only [j] at hl; omega
      rw [shift_apply_of_le x j hl, shift_apply_of_le x i hij]
      congr 1
      apply Fin.ext
      dsimp only [j]
      omega
    · have hij : i.val < k + l := by dsimp only [j] at hl; omega
      rw [shift_apply_of_lt x j (Nat.lt_of_not_ge hl), shift_apply_of_lt x i hij]
  · rw [shift_apply_of_lt _ i (Nat.lt_of_not_ge hk), shift_apply_of_lt _ i (by omega)]

omit [ContinuousAdd E] in
theorem shift_eq_zero_of_length_le {m k : ℕ} (h : m ≤ k) : shift (E := E) m k = 0 := by
  ext x : 1
  funext i
  have hi := i.isLt
  exact shift_apply_of_lt x i (by omega)

omit [ContinuousAdd E] in
/-- When the pole order is at most the highest jet degree, the kernel of its
shift is contained in the positive jets. -/
theorem mem_range_shift_one_of_shift_eq_zero {m k : ℕ} (hkm : k ≤ m)
    (x : Fin (m + 1) → E) (hx : shift (m + 1) k x = 0) :
    x ∈ Set.range (shift (E := E) (m + 1) 1) := by
  rw [range_shift]
  intro i hi
  let j : Fin (m + 1) := ⟨k, by omega⟩
  have h := congrFun hx j
  rw [shift_apply_of_le x j (le_refl k)] at h
  have e : (⟨j.val - k, by omega⟩ : Fin (m + 1)) = i := by
    apply Fin.ext
    dsimp only [j]
    omega
  exact e ▸ h

omit [ContinuousAdd E] in
/-- At the same length, the kernel of the first shift is contained in the
range of the pole-order shift. -/
theorem mem_range_shift_of_shift_one_eq_zero {m k : ℕ} (hkm : k ≤ m)
    (x : Fin (m + 1) → E) (hx : shift (m + 1) 1 x = 0) :
    x ∈ Set.range (shift (E := E) (m + 1) k) := by
  rw [range_shift]
  intro i hi
  have hv := i.isLt
  let j : Fin (m + 1) := ⟨i.val + 1, by omega⟩
  have hj : 1 ≤ j.val := by dsimp only [j]; omega
  have h := congrFun hx j
  rw [shift_apply_of_le x j hj] at h
  have e : (⟨j.val - 1, by omega⟩ : Fin (m + 1)) = i := by
    apply Fin.ext
    dsimp only [j]
    omega
  exact e ▸ h

end Langlands.Analysis.CoefficientJetMaps
