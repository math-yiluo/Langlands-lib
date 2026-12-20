import Langlands.Covering.KazhdanPatterson.KPTraceSpinColumnAverage

/-! # Spin-weighted integration over a row above a general lower block -/

noncomputable section
set_option maxHeartbeats 400000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix MeasureTheory Finset
open Langlands.QuadraticForm.CliffordSpinLift (unit)
attribute [local instance] starRingOfComm

variable {k : ℕ}
local notation:max "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation:max "V" n:max => (Fin n → ℝ)
local notation "Q" => (realSpinForm (k+1))
local notation "A" => (CliffordAlgebra Q)
local notation "Spin" => (RealCliffordSpin (k+1))
local notation "πₛ" => (realCliffordSpinProjection (k+1))

private theorem orthogonal_mul {L R : M k} (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) :
    (L * R)ᵀ * (L * R) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hL, Matrix.one_mul, hR]

theorem RealSingularFrames.orthogonal_mul {T U W L R : M k} {d : V k}
    (h : RealSingularFrames T d U W) (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) :
    RealSingularFrames (L * T * Rᵀ) d (L * U) (R * W) := by
  refine ⟨h.pos, KPArchRadial.orthogonal_mul hL h.left,
    KPArchRadial.orthogonal_mul hR h.right, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul, Matrix.mul_assoc, h.mul,
      Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, transpose_transpose, Matrix.transpose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc Tᵀ, ← Matrix.mul_assoc Lᵀ, hL, Matrix.one_mul, h.transpose_mul,
      Matrix.mul_assoc]

theorem RealSingularFrames.orientRight {T L R : M k} {d : V k}
    (h : RealSingularFrames T d L R) : ∃ U W, RealSingularFrames T d U W ∧ W.det = 1 := by
  rcases isEmpty_or_nonempty (Fin k) with he|hi
  · exact ⟨L, R, h, by rw [Subsingleton.elim R 1, det_one]⟩
  obtain ⟨i⟩ := hi
  have hd := congrArg Matrix.det h.right
  rw [det_mul, det_transpose, det_one] at hd
  let f := fun j : Fin k => if i = j then R.det else 1
  let D := diagonal f
  have hD : Dᵀ * D = 1 := by
    rw [show Dᵀ = D from diagonal_transpose _, diagonal_mul_diagonal]
    simp [f, apply_ite (fun z : ℝ => z * z), hd]
  have hc : diagonal d * D = D * diagonal d := by
    simp only [D, diagonal_mul_diagonal, mul_comm]
  refine ⟨L * D, R * D, ⟨h.pos, KPArchRadial.orthogonal_mul h.left hD,
    KPArchRadial.orthogonal_mul h.right hD, ?_, ?_⟩, ?_⟩
  · rw [← Matrix.mul_assoc, h.mul, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h.transpose_mul, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  · simpa [det_mul, D, det_diagonal, f] using hd

/-- Continuous lift of the polar factor along a family of first rows.
The starting point over the zero row can be any lift. -/
structure IsSpinRow (t : ℝ) (S : M k) (s : V k → Spin) : Prop where
  continuous : Continuous s
  proj (w : V k) : (πₛ (s w)).val = realPolar (realExtendRow t w S)

variable {t : ℝ} {S L R : Matrix (Fin k) (Fin k) ℝ} {x : Fin k → ℝ}
  {s σ : (Fin k → ℝ) → RealCliffordSpin (k+1)}

theorem RealSingularFrames.polar_zero_row (h : RealSingularFrames S x L R) (ht : 0 < t) :
    realPolar (realExtendRow t 0 S) = realBlock (realPolar S) := by
  have he := h.extendRow t 0
  rw [mulVec_zero, realExtendRow_diagonal] at he
  have hp : (diagonal (Fin.cons t x) : M (k+1)).PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    cases i using Fin.cases
    · exact ht
    · exact h.pos _
  rw [he, realPolar_orthogonal_mul (realBlock_orthogonal h.left) hp.isUnit
    (realBlock_orthogonal h.right), realPolar_posDef hp, Matrix.mul_one, transpose_realBlock,
    ← realBlock_mul, h.polar]

private theorem IsSpinRow.frame_proj (hs : IsSpinRow t S s) (h : RealSingularFrames S x L R)
    (ht : 0 < t) (hσ : IsSpinColumn t x σ) {r : Spin} (hr : (πₛ r).val = realBlock R)
    (w : V k) : πₛ (s (R *ᵥ w)) = πₛ (s 0 * r * σ w * r⁻¹) := by
  apply mul_right_cancel (b := πₛ r)
  rw [← map_mul _ (_ * r⁻¹) r, inv_mul_cancel_right]
  apply Subtype.ext
  rw [map_mul, map_mul]
  change (πₛ (s (R *ᵥ w))).val * (πₛ r).val = (πₛ (s 0)).val * (πₛ r).val * (πₛ (σ w)).val
  have hu : IsUnit (realExtendRow t w (diagonal x)) := by
    rw [isUnit_iff_isUnit_det, det_realExtendRow, det_diagonal]
    exact isUnit_iff_ne_zero.mpr (mul_pos ht (prod_pos fun j _ => h.pos j)).ne'
  have hR := realBlock_orthogonal h.right
  rw [hs.proj, h.extendRow, realPolar_orthogonal_mul (realBlock_orthogonal h.left) hu hR,
    hr, Matrix.mul_assoc _ (realBlock R)ᵀ, hR, Matrix.mul_one, hs.proj, h.polar_zero_row ht,
    h.polar, realBlock_mul, ← transpose_realBlock, Matrix.mul_assoc _ (realBlock R)ᵀ,
    hR, Matrix.mul_one, hσ.proj]

theorem IsSpinRow.frame_eq (hs : IsSpinRow t S s) (h : RealSingularFrames S x L R)
    (ht : 0 < t) (hσ : IsSpinColumn t x σ) {r : Spin} (hr : (πₛ r).val = realBlock R)
    (w : V k) : s (R *ᵥ w) = s 0 * r * σ w * r⁻¹ := by
  have hc : Continuous (fun v => s (R *ᵥ v)) :=
    hs.continuous.comp (Matrix.toLin' R).continuous_of_finiteDimensional
  have hc' : Continuous (fun v => s 0 * r * σ v * r⁻¹) :=
    (continuous_const.mul hσ.continuous).mul continuous_const
  apply congrFun (a := w)
  exact (realCliffordSpinProjection_isCoveringMap (k+1)).eq_of_comp_eq hc hc'
    (funext (hs.frame_proj h ht hσ hr)) 0 (by simp [hσ.zero])

private def spinRowFunctional (p : A →ₗ[ℝ] ℂ) (z r : Spin) : A →ₗ[ℝ] ℂ :=
  p.comp ((LinearMap.mulRight ℝ (unit Q r⁻¹ : A)).comp
    (LinearMap.mulLeft ℝ (unit Q (z * r) : A)))

private theorem spinRowFunctional_apply (p : A →ₗ[ℝ] ℂ) (z r b : Spin) :
    spinRowFunctional p z r (unit Q b) = p (unit Q (z * r * b * r⁻¹)) := by
  change p ((unit Q (z * r) : A) * (unit Q b : A) * (unit Q r⁻¹ : A)) = _
  rw [map_mul (unit Q) (_ * b), map_mul (unit Q) (z * r)]
  rfl

private theorem integral_orthogonal {F : V k → ℂ} (hF : Measurable F) (hR : Rᵀ * R = 1) :
    (∫ v, F (R *ᵥ v)) = ∫ v, F v := by
  have h := measurePreserving_real_mulVec hR
  rw [← integral_map h.measurable.aemeasurable (f := F) hF.aestronglyMeasurable, h.map_eq]

/-- Comparison for arbitrary lower blocks in the prescribed singular frames. -/
theorem integral_spinRow_weighted {T U W : M k} {d : V k} {a : ℝ}
    (hd : Function.Injective d) (ha : 0 < a) (hT : RealSingularFrames T d U W)
    (hS : RealSingularFrames S (d ^ 2) L R) (hs : IsSpinRow (a ^ 2) S s)
    {F J : V k → ℂ} (hF : Measurable F) (hJ : Measurable J) (hi : Integrable J)
    (p : A →ₗ[ℝ] ℂ)
    (hFJ : ∀ v w : V k, ∀ u : V (k+1), StrictMono (u ^ 2) → ∀ P Q' P' Q'',
      RealSingularFrames (realExtendRow a v T) u P Q' →
      RealSingularFrames (realExtendRow (a ^ 2) w S) (u ^ 2) P' Q'' →
      p (unit Q (s w)) * F v = Real.sqrt (triangularWeight 2 (u ^ 2)) • J w) :
    p (unit Q (s 0)) * (∫ v, F v) = Real.sqrt (triangularWeight 2 (d ^ 2)) • (∫ w, J w) := by
  obtain ⟨L', R', hS', hdR⟩ := hS.orientRight
  have hr : realBlock R' ∈ specialOrthogonalGroup (Fin (k+1)) ℝ :=
    mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ _).mpr
      (realBlock_orthogonal hS'.right), (det_realBlock _).trans hdR⟩
  obtain ⟨r, hr⟩ := realCliffordSpinProjection_surjective _ ⟨realBlock R', hr⟩
  have hr' : (πₛ r).val = realBlock R' := congrArg Subtype.val hr
  obtain ⟨σ, hσ⟩ := exists_spinColumn hS'.pos (sq_pos_of_pos ha)
  let q := spinRowFunctional p (s 0) r
  have hq : q 1 = p (unit Q (s 0)) := by
    simpa [q] using spinRowFunctional_apply p (s 0) r 1
  have hW := measurePreserving_real_mulVec hT.right
  have hR := measurePreserving_real_mulVec hS'.right
  rw [← hq, ← integral_orthogonal hF hT.right, ← integral_orthogonal hJ hS'.right]
  refine integral_spinColumn_weighted (k := k) (F := fun v => F (W *ᵥ v))
    (J := fun w => J (R' *ᵥ w)) hd hT.pos ha hσ (hF.comp hW.measurable) (hJ.comp hR.measurable)
    (hR.integrable_comp_of_integrable hi) q ?_
  intro v w u hu A₁ A₂ A₃ A₄ h₁ h₂
  have h₃ := h₁.orthogonal_mul (realBlock_orthogonal hT.left) (realBlock_orthogonal hT.right)
  have h₄ := h₂.orthogonal_mul (realBlock_orthogonal hS'.left) (realBlock_orthogonal hS'.right)
  rw [← hT.extendRow] at h₃
  rw [← hS'.extendRow] at h₄
  have he := hFJ (W *ᵥ v) (R' *ᵥ w) u hu _ _ _ _ h₃ h₄
  rw [hs.frame_eq hS' (sq_pos_of_pos ha) hσ hr', ← spinRowFunctional_apply] at he
  exact he

end Langlands.KazhdanPatterson.KPArchRadial
