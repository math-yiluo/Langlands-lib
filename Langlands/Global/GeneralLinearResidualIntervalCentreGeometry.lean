import Langlands.Global.GeneralLinearResidualIntervalParameters
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean geometry of the interval centres

The imaginary translation of an interval repeats at every block of
that interval. The Euclidean norm of the original block parameters
therefore weights each centre by the length of its interval. A centred
coordinate vector gives a direction in which just one centre changes
relative to all the others.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ}

/-- Expand an imaginary centre translation into one coordinate per block. -/
def intervalCentreExpand (m d : Fin k → ℕ) :
    IntervalCentreSpace m d →ₗ[ℝ] EuclideanSpace ℝ (Σ i, Fin (m i)) where
  toFun z := WithLp.toLp 2 (fun p => z.val p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem intervalCentreExpand_apply (m d : Fin k → ℕ)
    (z : IntervalCentreSpace m d) (p : Σ i, Fin (m i)) :
    intervalCentreExpand m d z p = z.val p.1 := rfl

theorem intervalCentreExpand_injective (m d : Fin k → ℕ) (hm : ∀ i, 0 < m i) :
    Function.Injective (intervalCentreExpand m d) := by
  intro z z' h
  apply Subtype.ext
  funext i
  exact congrArg (fun x : EuclideanSpace ℝ (Σ j, Fin (m j)) => x ⟨i, ⟨0, hm i⟩⟩) h

/-- The imaginary translations as a subspace of the Euclidean block parameter space. -/
abbrev IntervalCentreEuclideanSpace (m d : Fin k → ℕ) :=
  LinearMap.range (intervalCentreExpand m d)

/-- Nonempty intervals identify the centre space with the Euclidean subspace of
block parameters constant on each interval and of rank-weighted sum zero. -/
def intervalCentreEuclideanEquiv (m d : Fin k → ℕ) (hm : ∀ i, 0 < m i) :
    IntervalCentreSpace m d ≃ₗ[ℝ] IntervalCentreEuclideanSpace m d :=
  LinearEquiv.ofInjective _ (intervalCentreExpand_injective m d hm)

theorem norm_sq_intervalCentreEuclideanEquiv (m d : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (z : IntervalCentreSpace m d) :
    ‖intervalCentreEuclideanEquiv m d hm z‖ ^ 2 = ∑ i, (m i : ℝ) * (z.val i) ^ 2 := by
  change ‖intervalCentreExpand m d z‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  simp [intervalCentreExpand_apply, Real.norm_eq_abs, sq_abs, nsmul_eq_mul]

/-- Change one centre while subtracting a common translation to retain the
rank-weighted centre equation. -/
def intervalCentreDirection (m d : Fin k → ℕ) (t : Fin k)
    (hw : ∑ i, ((m i * d i : ℕ) : ℝ) ≠ 0) : IntervalCentreSpace m d :=
  ⟨fun i => (if i = t then (1 : ℝ) else 0) -
      ((m t * d t : ℕ) : ℝ) / ∑ j, ((m j * d j : ℕ) : ℝ), by
    rw [LinearMap.mem_ker, intervalCentreForm_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum : ∑ i, ((m i * d i : ℕ) : ℝ) * (if i = t then (1 : ℝ) else 0) =
        ((m t * d t : ℕ) : ℝ) := by
      simp [mul_ite]
    rw [hsum, mul_div_assoc', mul_comm (∑ i, ((m i * d i : ℕ) : ℝ)),
      mul_div_cancel_right₀ _ hw, sub_self]⟩

theorem intervalCentreDirection_difference (m d : Fin k → ℕ) (t i j : Fin k)
    (hw : ∑ a, ((m a * d a : ℕ) : ℝ) ≠ 0) :
    (intervalCentreDirection m d t hw).val i - (intervalCentreDirection m d t hw).val j =
      (if i = t then (1 : ℝ) else 0) - (if j = t then (1 : ℝ) else 0) := by
  unfold intervalCentreDirection
  simp only
  ring

/-- With another interval present, there is a Euclidean unit direction whose
centre differences vary by a common positive slope at the distinguished interval. -/
theorem exists_unit_intervalCentreDirection (m d : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (t : Fin k) (ht : ∃ j, j ≠ t) (hw : ∑ a, ((m a * d a : ℕ) : ℝ) ≠ 0) :
    ∃ (u : IntervalCentreEuclideanSpace m d) (a : ℝ), ‖u‖ = 1 ∧ 0 < a ∧
      ∀ i j, ((intervalCentreEuclideanEquiv m d hm).symm u).val i -
          ((intervalCentreEuclideanEquiv m d hm).symm u).val j =
        a * ((if i = t then (1 : ℝ) else 0) - (if j = t then (1 : ℝ) else 0)) := by
  obtain ⟨j, hj⟩ := ht
  let e := intervalCentreEuclideanEquiv m d hm
  let v := e (intervalCentreDirection m d t hw)
  have hv : v ≠ 0 := by
    intro hv
    have hd : intervalCentreDirection m d t hw = 0 := by
      apply e.injective
      simpa only [e.map_zero] using hv
    have hdiff := intervalCentreDirection_difference m d t t j hw
    simp [hd, hj] at hdiff
  let a := ‖v‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hv)
  refine ⟨a • v, a, ?_, ha, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · intro i j
    change (e.symm (a • v)).val i - (e.symm (a • v)).val j = _
    rw [map_smul, show e.symm v = intervalCentreDirection m d t hw from e.symm_apply_apply _]
    change a * (intervalCentreDirection m d t hw).val i -
        a * (intervalCentreDirection m d t hw).val j = _
    rw [← mul_sub, intervalCentreDirection_difference]

end Langlands.Global.GeneralLinearResidual
