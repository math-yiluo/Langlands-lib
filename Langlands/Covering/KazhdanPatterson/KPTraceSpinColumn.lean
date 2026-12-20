import Langlands.Covering.KazhdanPatterson.KPTraceSpinReflection
import Langlands.Covering.KazhdanPatterson.KPTraceRealPolar
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-! # The real column comparison with a lifted polar factor -/

noncomputable section
set_option maxHeartbeats 300000
namespace Langlands.KazhdanPatterson.KPArchRadial

open MeasureTheory Matrix Finset
open Langlands.QuadraticForm.CliffordSpinLift (unit)
attribute [local instance] starRingOfComm

variable {k : ℕ}
local notation "V" => (Fin k → ℝ)
local notation "Spin" => (RealCliffordSpin (k+1))
local notation "Q" => (realSpinForm (k+1))
local notation "πₛ" => (realCliffordSpinProjection (k+1))

/-- A continuous lift of the orthogonal polar factor on the row family,
normalized at the zero row. -/
structure IsSpinColumn (t : ℝ) (x : V) (s : V → Spin) : Prop where
  continuous : Continuous s
  zero : s 0 = 1
  proj (w : V) : (πₛ (s w)).val = realPolar (realExtendRow t w (diagonal x))

private theorem det_border_pos {x : V} {t : ℝ} (hx : ∀ i, 0 < x i) (ht : 0 < t) (w : V) :
    0 < (realExtendRow t w (diagonal x)).det := by
  rw [det_realExtendRow, det_diagonal]
  exact mul_pos ht (prod_pos fun i _ => hx i)

theorem realExtendRow_diagonal (t : ℝ) (x : V) :
    realExtendRow t 0 (diagonal x) = diagonal (Fin.cons t x) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [diagonal_apply, Ne.symm (Fin.succ_ne_zero _)]

theorem exists_spinColumn {x : V} {t : ℝ} (hx : ∀ i, 0 < x i) (ht : 0 < t) :
    ∃ s, IsSpinColumn t x s := by
  have hu (w : V) : IsUnit (realExtendRow t w (diagonal x)) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_border_pos hx ht w).ne')
  let U : C(V, specialOrthogonalGroup (Fin (k+1)) ℝ) :=
    ⟨fun w => ⟨realPolar (realExtendRow t w (diagonal x)), mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff' _ _).mpr (realPolar_orthogonal (hu w)),
        realPolar_det_pos (det_border_pos hx ht w)⟩⟩,
      (continuous_realPolar (continuous_realExtendRow t (diagonal x)) hu).subtype_mk _⟩
  have hU : πₛ 1 = U 0 := by
    rw [map_one]
    apply Subtype.ext
    change 1 = realPolar (realExtendRow t 0 (diagonal x))
    rw [realExtendRow_diagonal, realPolar_posDef]
    apply posDef_diagonal_iff.mpr
    intro i
    cases i using Fin.cases
    · exact ht
    · exact hx _
  obtain ⟨s, ⟨hs, he⟩, _⟩ := (realCliffordSpinProjection_isCoveringMap (k+1)).existsUnique_continuousMap_lifts
    U 0 1 hU
  exact ⟨s, s.continuous, hs, fun w => congrArg Subtype.val (congrFun he w)⟩

theorem measurePreserving_real_mulVec {R : Matrix (Fin k) (Fin k) ℝ} (hR : Rᵀ * R = 1) :
    MeasurePreserving (fun v => R *ᵥ v) volume volume := by
  have hd : |(Matrix.toLin' R).det| = 1 := by
    rw [LinearMap.det_toLin']
    have he := congrArg Matrix.det hR
    rw [det_mul, det_transpose, det_one] at he
    rcases sq_eq_one_iff.mp (show R.det ^ 2 = 1 by rw [sq, he]) with h|h <;> simp [h]
  have hne : (Matrix.toLin' R).det ≠ 0 := abs_pos.mp (by rw [hd]; norm_num)
  change MeasurePreserving (Matrix.toLin' R) volume volume
  refine ⟨(Matrix.toLin' R).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, abs_inv, hd]
  simp

private theorem reflect_border (i : Fin (k+1)) (t : ℝ) (x : V) :
    ∃ f : V → V, Continuous f ∧ MeasurePreserving f volume volume ∧ f 0 = 0 ∧
      (∀ w, (f w) ^ 2 = w ^ 2) ∧ ∀ w,
      realExtendRow t (f w) (diagonal x) = realSpinReflection i *
        realExtendRow t w (diagonal x) * (realSpinReflection i)ᵀ := by
  let d : Fin (k+1) → ℝ := fun j => if i = j then -1 else 1
  have hd (j) : d j * d j = 1 := by simp [d, apply_ite (fun a : ℝ => a * a)]
  let D := diagonal (fun j : Fin k => d 0 * d j.succ)
  have hD : Dᵀ * D = 1 := by
    rw [show Dᵀ = D from diagonal_transpose _, diagonal_mul_diagonal]
    simp only [mul_mul_mul_comm (d 0) _ (d 0), hd, one_mul, diagonal_one]
  refine ⟨fun w => D *ᵥ w, (Matrix.toLin' D).continuous_of_finiteDimensional,
    measurePreserving_real_mulVec hD, Matrix.mulVec_zero _, ?_, ?_⟩
  · intro w
    ext j
    simp only [Pi.pow_apply, D, mulVec_diagonal, mul_pow]
    simp only [sq, hd, one_mul]
  · intro w
    change realExtendRow t (D *ᵥ w) (diagonal x) =
      diagonal d * realExtendRow t w (diagonal x) * (diagonal d)ᵀ
    rw [diagonal_transpose]
    ext a b
    rw [mul_diagonal, diagonal_mul]
    cases a using Fin.cases <;> cases b using Fin.cases
    · simp only [realExtendRow_zero_zero, mul_right_comm (d 0) t, hd, one_mul]
    · simp only [realExtendRow_zero_succ, D, mulVec_diagonal]
      ring
    · simp
    · simp only [realExtendRow_succ_succ, diagonal_apply]
      split
      · next h => rw [h, mul_right_comm, hd, one_mul]
      · simp

variable {x : Fin k → ℝ} {t : ℝ} {s : (Fin k → ℝ) → RealCliffordSpin (k+1)}

theorem IsSpinColumn.integral_unit (hs : IsSpinColumn t x s) (hx : ∀ i, 0 < x i) (ht : 0 < t)
    {G : V → ℂ} (hG : Integrable G)
    (he : ∀ v w : V, v ^ 2 = w ^ 2 → G v = G w) (p : CliffordAlgebra Q →ₗ[ℝ] ℂ) :
    (∫ w, p (unit Q (s w)) * G w) = p 1 * ∫ w, realSpinTrace (k+1) (s w) • G w := by
  refine integral_realSpinUnit (m := k+1) (X := V) (μ := volume) (g := G) (s := s)
    hs.continuous 0 hs.zero hG (fun i => ?_) p
  obtain ⟨f, hf, hμ, h0, hf2, hm⟩ := reflect_border i t x
  refine ⟨f, hf, hμ, h0, fun w => he _ _ (hf2 w), fun w => ?_⟩
  have hd : (realSpinReflection i)ᵀ * realSpinReflection i = 1 := by
    rw [show (realSpinReflection i)ᵀ = realSpinReflection i from diagonal_transpose _,
      realSpinReflection_sq]
  have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_border_pos hx ht w).ne')
  rw [hs.proj, hs.proj, hm, realPolar_orthogonal_mul hd hu hd, Matrix.mul_assoc _ _ (realSpinReflection i),
    hd, Matrix.mul_one]

theorem IsSpinColumn.trace_eq (hs : IsSpinColumn t x s) (hx : Function.Injective x)
    (hx0 : ∀ i, 0 < x i) (ht : 0 < t) {P : ℝ} (hp : P = t * ∏ i, x i)
    {y w : V} (hy : y ∈ columnDomain x P)
    (hw : columnSquares (x ^ 2) (P ^ 2) (y ^ 2) = w ^ 2) :
    realSpinTrace (k+1) (s w) = realColumnWeight x (withProduct P y) := by
  have hc : Continuous (fun v => realSpinTrace (k+1) (s v)) :=
    (continuous_realSpinTrace (k+1)).comp hs.continuous
  refine realColumnWeight_of_continuous (k := k) (v := w) (x := x) (y := y) (P := P) (t := t)
    (s := fun v => realSpinTrace (k+1) (s v)) hx hx0 ht hp hy hw
    hc (by simp [hs.zero]) ?_
  intro v u L R h
  rw [← h.polar, ← hs.proj, det_one_add_realCliffordSpinProjection]

/-- The one-row comparison. The linear row family has diagonal `a,d`, and
the spin row family has diagonal `a²,d²`. Corresponding frames have singular
values `u` and `u²`, respectively. -/
theorem integral_spinColumn {d : V} {a : ℝ} (hd : Function.Injective d)
    (hd0 : ∀ i, 0 < d i) (ha : 0 < a) (hs : IsSpinColumn (a ^ 2) (d ^ 2) s)
    {F G : V → ℂ} (hF : Measurable F) (hG : Measurable G) (hi : Integrable G)
    (he : ∀ v w : V, v ^ 2 = w ^ 2 → G v = G w) (p : CliffordAlgebra Q →ₗ[ℝ] ℂ)
    (hFG : ∀ v w : V, ∀ u : Fin (k+1) → ℝ, StrictMono (u ^ 2) → ∀ L R L' R',
      RealSingularFrames (realExtendRow a v (diagonal d)) u L R →
      RealSingularFrames (realExtendRow (a ^ 2) w (diagonal (d ^ 2))) (u ^ 2) L' R' →
      F v = Real.sqrt (triangularWeight 2 (u ^ 2)) • G w) :
    p 1 * (∫ v, F v) = Real.sqrt (triangularWeight 2 (d ^ 2)) •
      (∫ w, p (unit Q (s w)) * G w) := by
  let P := a ^ 2 * ∏ i, d i ^ 2
  have ht := sq_pos_of_pos ha
  have hx : Function.Injective (d ^ 2) := injective_pow_pos (by decide : 0 < 2) hd hd0
  have hx0 : ∀ i, 0 < (d ^ 2) i := fun i => sq_pos_of_pos (hd0 i)
  have hp : 0 < P := mul_pos ht (prod_pos fun i _ => hx0 i)
  rw [hs.integral_unit hx0 ht hi he, ← mul_smul_comm]
  congr 1
  rw [← integral_smul]
  refine integral_real_column_sq hp hx hx0 hF (measurable_const.smul
    (((continuous_realSpinTrace (k+1)).comp hs.continuous).measurable.smul hG)) ?_
  intro y hy v w hv hw
  let u := fun j => Real.sqrt (withProduct P y j)
  have hu : ∀ j, 0 < u j := fun j => Real.sqrt_pos.mpr (hy.1 j)
  have hu2 : withProduct P y = u ^ 2 := by
    ext j
    exact (Real.sq_sqrt (hy.1 j).le).symm
  obtain ⟨L, R, h⟩ := exists_realSingularFrames_border (v := v) hd hd0 ha rfl hy hv hu hu2
  obtain ⟨L', R', h'⟩ := exists_realSingularFrames_border_sq (v := w) hx hx0 ht rfl hy hw
  have hf := hFG v w u (hu2 ▸ hy.2.1) L R L' R' h (hu2 ▸ h')
  rw [hf, ← hu2, hs.trace_eq hx hx0 ht rfl hy hw,
    ← columnWeight_mul_triangularWeight (by decide : 0 < 2) hx0,
    Real.sqrt_mul (columnWeight_pos (by decide : 0 < 2) hx0 hy.1).le,
    mul_smul, smul_comm (realColumnWeight _ _), smul_comm (realColumnWeight _ _)]
  rfl

end Langlands.KazhdanPatterson.KPArchRadial
