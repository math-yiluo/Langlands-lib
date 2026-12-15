import Langlands.Global.GeneralLinearResidualIntervalGramPlane

/-! # Block slots after an interval join -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (t : Fin (n + 1)) (h : Fin n)

/-- The old slot at a given position of the merged array. -/
def intervalJoinOldSlot (p : Σ i, Fin (intervalJoinLengths m t h i)) : Σ i, Fin (m i) :=
  if hp : p.1 = h then
    Fin.append (fun j => (⟨t,j⟩ : Σ i, Fin (m i))) (fun j => ⟨t.succAbove h,j⟩)
      (Fin.cast (by simp [intervalJoinLengths, hp]) p.2)
  else ⟨t.succAbove p.1, Fin.cast (by simp [intervalJoinLengths, hp]) p.2⟩

theorem intervalJoinOldSlot_bijective : Function.Bijective (intervalJoinOldSlot m t h) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · have he : m t + m (t.succAbove h) = intervalJoinLengths m t h h := by simp [intervalJoinLengths]
    rintro ⟨i,j⟩
    induction i using t.succAboveCases with
    | p i =>
      by_cases hi : i = h
      · subst i
        refine ⟨⟨h, Fin.cast he (Fin.natAdd (m t) j)⟩, ?_⟩
        simp [intervalJoinOldSlot]
      · have he' : m (t.succAbove i) = intervalJoinLengths m t h i := by simp [intervalJoinLengths, hi]
        refine ⟨⟨i, Fin.cast he' j⟩, ?_⟩
        simp [intervalJoinOldSlot, hi]
    | x =>
      refine ⟨⟨h, Fin.cast he (Fin.castAdd (m (t.succAbove h)) j)⟩, ?_⟩
      simp [intervalJoinOldSlot]
  · rw [Fintype.card_sigma, Fintype.card_sigma, Fin.sum_univ_succAbove _ t]
    simp only [Fintype.card_fin]
    simp [intervalJoinLengths, Finset.sum_add_distrib]

/-- Concatenation keeps the order of each interval and fixes all other slots. -/
def intervalJoinSlotEquiv : (Σ i, Fin (m i)) ≃ (Σ i, Fin (intervalJoinLengths m t h i)) :=
  (Equiv.ofBijective _ (intervalJoinOldSlot_bijective m t h)).symm

theorem intervalJoinSlotEquiv_array (x : Fin (n + 1) → ℂ) (y : Fin n → ℂ)
    (hjoin : Fin.append (intervalArray (m t) (x t)) (intervalArray (m (t.succAbove h)) (x (t.succAbove h))) =
      intervalArray (m t + m (t.succAbove h)) (y h))
    (hrest : ∀ i ≠ h, x (t.succAbove i) = y i) (p : Σ i, Fin (m i)) :
    let q := intervalJoinSlotEquiv m t h p
    intervalArray (m p.1) (x p.1) p.2 = intervalArray (intervalJoinLengths m t h q.1) (y q.1) q.2 := by
  obtain ⟨⟨i,j⟩, rfl⟩ := (intervalJoinSlotEquiv m t h).symm.surjective p
  dsimp only
  rw [Equiv.apply_symm_apply]
  change intervalArray (m (intervalJoinOldSlot m t h ⟨i,j⟩).1) (x (intervalJoinOldSlot m t h ⟨i,j⟩).1)
    (intervalJoinOldSlot m t h ⟨i,j⟩).2 = intervalArray (intervalJoinLengths m t h i) (y i) j
  by_cases hi : i = h
  · subst i
    have he : m t + m (t.succAbove h) = intervalJoinLengths m t h h := by simp [intervalJoinLengths]
    obtain ⟨l, rfl⟩ := (finCongr he).surjective j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · have hh := congrFun hjoin (Fin.castAdd (m (t.succAbove h)) k)
      rw [Fin.append_left] at hh
      have hl : intervalJoinOldSlot m t h ⟨h, (finCongr he) (Fin.castAdd (m (t.succAbove h)) k)⟩ = ⟨t,k⟩ := by
        rw [finCongr_apply]
        simp [intervalJoinOldSlot]
      rw [hl]
      rw [finCongr_apply]
      simp only [intervalArray, intervalExponent, Fin.val_cast]
      simpa [finCongr_apply, intervalArray, intervalExponent, intervalJoinLengths] using hh
    · have hh := congrFun hjoin (Fin.natAdd (m t) k)
      rw [Fin.append_right] at hh
      have hl : intervalJoinOldSlot m t h ⟨h, (finCongr he) (Fin.natAdd (m t) k)⟩ = ⟨t.succAbove h,k⟩ := by
        rw [finCongr_apply]
        simp [intervalJoinOldSlot]
      rw [hl]
      rw [finCongr_apply]
      simp only [intervalArray, intervalExponent, Fin.val_cast]
      simpa [finCongr_apply, intervalArray, intervalExponent, intervalJoinLengths] using hh
  · have hl : intervalJoinOldSlot m t h ⟨i,j⟩ = ⟨t.succAbove i, Fin.cast (by simp [intervalJoinLengths, hi]) j⟩ := by
      simp [intervalJoinOldSlot, hi]
    rw [hl]
    simp [intervalArray, intervalExponent, intervalJoinLengths, hi, hrest i hi]
    rfl

end Langlands.Global.GeneralLinearResidual
