import Langlands.Covering.KazhdanPatterson.KPTraceSpinRadialPart
import Langlands.Covering.KazhdanPatterson.KPArchPolarConjugation

/-! # The principal spin coefficient for a real two-dimensional block -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.Matrix Real KPArchRadial
open scoped Matrix.Norms.Operator
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "GL" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ

namespace KPArchRadial

/-- Normalized trace of the principal spin lift of the polar rotation. -/
def spinHalfAngle (x : GL) : ℝ :=
  √((lengthParam x + realTrace x) / (2 * lengthParam x))

private theorem rotation_entries {U : M} (ho : Uᵀ * U = 1) (hd : U.det = 1) :
    U 1 1 = U 0 0 ∧ U 1 0 = -U 0 1 ∧ U 0 0 ^ 2 + U 0 1 ^ 2 = 1 := by
  have h₀ := congrArg (fun A : M => A 0 0) ho
  have h₁ := congrArg (fun A : M => A 1 1) ho
  simp only [mul_apply, Fin.sum_univ_two, transpose_apply, one_apply_eq] at h₀ h₁
  rw [det_fin_two] at hd
  have he : (U 1 1 - U 0 0) ^ 2 + (U 1 0 + U 0 1) ^ 2 = 0 := by
    linear_combination h₀ + h₁ - 2 * hd
  have ha : U 1 1 = U 0 0 := by nlinarith [sq_nonneg (U 1 0 + U 0 1)]
  have hb : U 1 0 = -U 0 1 := by nlinarith [sq_nonneg (U 1 1 - U 0 0)]
  exact ⟨ha, hb, by rw [ha] at h₁; nlinarith⟩

private theorem trace_polar {x : GL} (hx : 0 < x.val.det) :
    realTrace x = lengthParam x * realPolar x.val 0 0 := by
  let U := realPolar x.val
  let P := realPolarPositive x.val
  have hp : P.PosDef := realPolarPositive_posDef x.isUnit
  have hpt : Pᵀ = P := hp.isHermitian.eq
  have he : P 1 0 = P 0 1 := congrArg (fun A : M => A 0 1) hpt
  have hmul : x.val = U * P := (realPolar_mul_positive x.isUnit).symm
  obtain ⟨ha,hb,hu⟩ := rotation_entries (U := U) (realPolar_orthogonal x.isUnit)
    (realPolar_det_pos hx)
  let d := (radius x)⁻¹ * P.trace
  have hd : 0 < d := mul_pos (inv_pos.mpr (radius_pos x)) hp.trace_pos
  have ht : realTrace x = d * U 0 0 := by
    rw [realTrace_eq, hmul]
    simp only [d, trace_fin_two, mul_apply, Fin.sum_univ_two, ha, hb, he]
    ring
  have hw : realSkew x = d * U 0 1 := by
    change (project x).val 0 1 - (project x).val 1 0 = _
    rw [project_val, hmul]
    simp only [d, trace_fin_two, Matrix.smul_apply, smul_eq_mul, mul_apply, Fin.sum_univ_two,
      ha, hb, he]
    ring
  have hl : lengthParam x = d := by
    rw [lengthParam_polar rfl _ (det_project_pos hx), polarLength, ht, hw,
      mul_pow d (U 0 0), mul_pow d (U 0 1),
      ← mul_add, hu, mul_one, Real.sqrt_sq hd.le]
  rw [ht, hl]

theorem det_one_add_polar {x : GL} (hx : 0 < x.val.det) :
    (1 + realPolar x.val).det = 4 * ((lengthParam x + realTrace x) / (2 * lengthParam x)) := by
  have hd := realPolar_det_pos hx
  have ha := (rotation_entries (realPolar_orthogonal x.isUnit) hd).1
  have he : (1 + realPolar x.val).det = 2 + 2 * realPolar x.val 0 0 := by
    rw [det_fin_two] at hd ⊢
    simp
    linear_combination hd + ha
  rw [he, trace_polar hx]
  have hl := lengthParam_pos x
  field_simp
  ring

end KPArchRadial

namespace RealSpinCover
variable {E : Type} [Group E] [TopologicalSpace E]
    (C : RealSpinCover 2 E)

theorem coefficient_sq_two {e : E} (he : e ∈ C.positive) :
    C.coefficient e ^ 2 =
      (lengthParam (C.proj e) + realTrace (C.proj e)) / (2 * lengthParam (C.proj e)) := by
  have h := det_one_add_realCliffordSpinProjection 2 (C.spin e)
  rw [C.proj_spin he, det_one_add_polar ((C.mem_positive _).mp he)] at h
  rw [C.coefficient_of_mem he]
  linarith

theorem coefficient_one : C.coefficient 1 = 1 := by
  have h : C.spin 1 = 1 := C.injective_j (by
    rw [C.j_spin C.positive.one_mem, C.polarLift_one, map_one])
  rw [C.coefficient_of_mem C.positive.one_mem, h, realSpinTrace_one]

variable [IsTopologicalGroup E] [T2Space E] (σ : PolarSection C.proj)

theorem coefficient_principal {x : GL} (hx : 0 < x.val.det) (ht : -2 < realTrace x) :
    C.coefficient (σ.lift x) = spinHalfAngle x := by
  have hs {y : GL} (hy : y ∈ polarDomain) :
      C.coefficient (σ.lift y) ^ 2 = (lengthParam y + realTrace y) / (2 * lengthParam y) := by
    have he : σ.lift y ∈ C.positive := by rw [mem_positive, σ.proj y hy]; exact hy.1
    rw [C.coefficient_sq_two he, σ.proj y hy]
  have hpath (t : unitInterval) : polarPath hx ht t ∈ polarDomain :=
    mem_polarDomain_of_trace (segmentMatrix_det_pos hx ht t) (polarPath_trace hx ht t)
  let f := fun t => C.coefficient (σ.lift (polarPath hx ht t))
  have hc : Continuous f :=
    C.continuous_coefficient.comp (σ.cont.comp_continuous (continuous_polarPath hx ht) hpath)
  have hpos : 0 ≤ C.coefficient (σ.lift x) := by
    by_contra! hn
    have hz : 0 ∈ Set.Icc (f 1) (f 0) := by
      simp only [f, polarPath_one, polarPath_zero, σ.one, coefficient_one]
      exact ⟨hn.le, zero_le_one⟩
    obtain ⟨t,ht'⟩ := intermediate_value_univ 1 0 hc hz
    have hv := div_pos (hpath t).2 (mul_pos (by norm_num : (0 : ℝ) < 2)
      (lengthParam_pos (polarPath hx ht t)))
    rw [← hs (hpath t)] at hv
    change 0 < f t ^ 2 at hv
    simp [ht'] at hv
  rw [spinHalfAngle, ← hs (mem_polarDomain_of_trace hx ht), Real.sqrt_sq hpos]

end RealSpinCover
end Langlands.KazhdanPatterson
