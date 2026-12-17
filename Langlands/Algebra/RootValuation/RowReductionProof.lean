import Langlands.Algebra.RootValuation.OrbitIntegrality
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Lowering the determinant order by integral row operations -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

open PowerSeries

variable {K I : Type*} [Field K]

section Saturation

variable (A : Subring (I → PowerSeries K))

theorem mem_parameterSaturation_of_mem {b : I → PowerSeries K} (hb : b ∈ A) :
    b ∈ parameterSaturation A := by
  refine ⟨0, ?_⟩
  simpa only [pow_zero, one_mul] using hb

/-- The saturation by the common parameter, as a subring of the product. -/
def parameterSaturationSubring (hX : (fun _ : I => X) ∈ A) : Subring (I → PowerSeries K) where
  carrier := parameterSaturation A
  zero_mem' := mem_parameterSaturation_of_mem A A.zero_mem
  one_mem' := mem_parameterSaturation_of_mem A A.one_mem
  add_mem' := by
    rintro b c ⟨m, hb⟩ ⟨n, hc⟩
    let u : I → PowerSeries K := fun _ => X
    change u ^ m * b ∈ A at hb
    change u ^ n * c ∈ A at hc
    refine ⟨m + n, ?_⟩
    change u ^ (m + n) * (b + c) ∈ A
    rw [pow_add, mul_add, mul_assoc, mul_assoc, mul_left_comm _ _ b]
    exact A.add_mem (A.mul_mem (A.pow_mem hX n) hb) (A.mul_mem (A.pow_mem hX m) hc)
  mul_mem' := by
    rintro b c ⟨m, hb⟩ ⟨n, hc⟩
    let u : I → PowerSeries K := fun _ => X
    refine ⟨m + n, ?_⟩
    change u ^ (m + n) * (b * c) ∈ A
    rw [pow_add, mul_mul_mul_comm]
    exact A.mul_mem hb hc
  neg_mem' := by
    rintro b ⟨n, hb⟩
    refine ⟨n, ?_⟩
    change (fun _ : I => (X : PowerSeries K)) ^ n * -b ∈ A
    rw [mul_neg]
    exact A.neg_mem hb

variable (hX : (fun _ : I => X) ∈ A)

@[simp] theorem mem_parameterSaturationSubring {b : I → PowerSeries K} :
    b ∈ parameterSaturationSubring A hX ↔ b ∈ parameterSaturation A := Iff.rfl

theorem le_parameterSaturationSubring : A ≤ parameterSaturationSubring A hX :=
  fun _ hb => mem_parameterSaturation_of_mem A hb

/-- Repeating the saturation adds the two exponents, so gives no further elements. -/
@[simp] theorem parameterSaturation_idem :
    parameterSaturation (parameterSaturationSubring A hX) = parameterSaturation A := by
  apply Set.Subset.antisymm
  · rintro b ⟨n, m, h⟩
    exact ⟨m + n, by simpa only [pow_add, mul_assoc] using h⟩
  · exact fun _ hb => mem_parameterSaturation_of_mem (parameterSaturationSubring A hX) hb

end Saturation

variable [Fintype I] [DecidableEq I]

private theorem normalizedRelation (R : ValuationSubring K) (D : Matrix I I K)
    (hD : D.det = 0) :
    ∃ (i : I) (c : I → K), c i = 1 ∧ (∀ j, c j ∈ R) ∧ Matrix.vecMul c D = 0 := by
  obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hD
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => R.valuation (v j))
    ⟨k, Finset.mem_univ k⟩
  have hdiv (j : I) : ∃ a : R, (a : K) * v i = v j :=
    (R.valuation_le_iff _ _).mp (hmax j (Finset.mem_univ j))
  have hi : v i ≠ 0 := by
    obtain ⟨a, ha⟩ := hdiv k
    intro hi
    apply hk
    rw [← ha, hi, mul_zero]
    rfl
  refine ⟨i, (v i)⁻¹ • v, inv_mul_cancel₀ hi, ?_, ?_⟩
  · intro j
    obtain ⟨a, ha⟩ := hdiv j
    rw [Pi.smul_apply, smul_eq_mul, ← ha, mul_left_comm, inv_mul_cancel₀ hi, mul_one]
    exact a.property
  · rw [Matrix.smul_vecMul, h, smul_zero]

private theorem divideRelation (B : Matrix I I (PowerSeries K)) (c : I → K)
    (hc : Matrix.vecMul c (constantCoeff.mapMatrix B) = 0) :
    ∃ w : I → PowerSeries K, (∑ j, C (c j) • B j) = (X : PowerSeries K) • w := by
  have hdiv (k : I) : X ∣ (∑ j, C (c j) • B j) k := by
    rw [X_dvd_iff]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, constantCoeff_C]
    exact congrFun hc k
  choose w hw using hdiv
  exact ⟨w, funext hw⟩

private theorem reduceRow (R : ValuationSubring K) (A : Subring (I → PowerSeries K))
    (hC : ∀ a ∈ R, (fun _ : I => C a) ∈ A)
    (B : Matrix I I (PowerSeries K)) (hB : ∀ j, B j ∈ A) (h0 : constantCoeff B.det = 0) :
    ∃ M : Matrix I I (PowerSeries K), (∀ j, M j ∈ parameterSaturation A) ∧
      B.det = X * M.det := by
  rw [RingHom.map_det] at h0
  obtain ⟨i, c, hi, hc, hrel⟩ := normalizedRelation R _ h0
  obtain ⟨w, hw⟩ := divideRelation B c hrel
  refine ⟨B.updateRow i w, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · rw [hj, Matrix.updateRow_self]
      refine ⟨1, ?_⟩
      simp only [pow_one]
      change (X : PowerSeries K) • w ∈ A
      rw [← hw]
      exact A.sum_mem fun k _ => A.mul_mem (hC _ (hc k)) (hB k)
    · rw [Matrix.updateRow_ne hj]
      exact mem_parameterSaturation_of_mem A (hB j)
  · rw [← Matrix.det_updateRow_smul, ← hw,
      Matrix.det_updateRow_sum B i (fun j => C (c j)), hi, map_one, one_smul]

private theorem unitLeadingTerm_of_X_mul {R : ValuationSubring K} {s : PowerSeries K} {d : ℕ}
    (h : UnitLeadingTerm R (d + 1) (X * s)) : UnitLeadingTerm R d s := by
  constructor
  · intro n hn
    rw [← coeff_succ_X_mul]
    exact h.1 _ (Nat.succ_lt_succ hn)
  · simpa only [coeff_succ_X_mul] using h.2

/-- Integral row operations and division by the parameter produce a determinant
with unit constant coefficient over the parameter saturation. -/
theorem rowReduction : RowReductionStatement := by
  intro K I _ _ _ R A hC hX B d hB hd
  induction d generalizing A B with
  | zero => exact ⟨B, fun i => mem_parameterSaturation_of_mem A (hB i), hd⟩
  | succ d ih =>
    have h0 : constantCoeff B.det = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hd.1 0 (Nat.succ_pos d)
    obtain ⟨M, hM, hdet⟩ := reduceRow R A hC B hB h0
    rw [hdet] at hd
    have hle := le_parameterSaturationSubring A hX
    obtain ⟨N, hN, hunit⟩ := ih (parameterSaturationSubring A hX)
      (fun a ha => hle (hC a ha)) (hle hX) M hM (unitLeadingTerm_of_X_mul hd)
    rw [parameterSaturation_idem] at hN
    exact ⟨N, hN, hunit⟩

end Langlands.RootValuation
