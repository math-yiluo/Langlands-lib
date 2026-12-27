import Langlands.Endoscopy.EllipticSL2.RealConeOrbit
import Langlands.Endoscopy.EllipticSL2.RealConeShear

/-! # A logarithmic chart on the real Jordan quotient -/

noncomputable section
open scoped MatrixGroups
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] orbitMeasurable
attribute [local instance] sl2_locallyCompact sl2_secondCountable orbitBorel
set_option autoImplicit false

variable {x ε : ℝ} {hx : x ^ 2 = 1} (he : ε ^ 2 = 1)

/-- The orbit map on the quotient by the centralizer of the signed Jordan block. -/
def orb (q : orbitQuotient (jordan hx ε)) : SL(2, ℝ) :=
  twistedOrbitFunction (MonoidHom.id _) (jordan hx ε) id q

theorem orb_continuous (hx : x ^ 2 = 1) (ε : ℝ) :
    Continuous (orb (hx := hx) (ε := ε)) := by
  apply (leftQuotient_isOpenQuotientMap (orbitCentralizer (jordan hx ε))).isQuotientMap.continuous_iff.mpr
  exact (continuous_inv.mul continuous_const).mul continuous_id

theorem orb_injective (hx : x ^ 2 = 1) (ε : ℝ) :
    Function.Injective (orb (hx := hx) (ε := ε)) := by
  intro q r
  induction q using Quotient.inductionOn with
  | h g =>
    induction r using Quotient.inductionOn with
    | h k =>
      intro h
      change g⁻¹ * jordan hx ε * g = k⁻¹ * jordan hx ε * k at h
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      change (k * g⁻¹)⁻¹ * jordan hx ε * (k * g⁻¹) = jordan hx ε
      calc
        _ = g * (k⁻¹ * jordan hx ε * k) * g⁻¹ := by group
        _ = _ := by rw [← h]; group

theorem orb_right (q : orbitQuotient (jordan hx ε)) (g : SL(2, ℝ)) :
    orb (rightTranslate _ g q) = g⁻¹ * orb q * g := by
  induction q using Quotient.inductionOn with
  | h k =>
    change (k * g)⁻¹ * jordan hx ε * (k * g) = g⁻¹ * (k⁻¹ * jordan hx ε * k) * g
    group

include he in
theorem orb_trace_sign (q : orbitQuotient (jordan hx ε)) :
    (orb q).val.trace = 2 * x ∧ 0 < ε * ((orb q).val 0 1 - (orb q).val 1 0) := by
  apply (isConj_iff_trace_sign hx he _).mp
  induction q using Quotient.inductionOn with
  | h g => exact isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]; rfl⟩

include he in
theorem height_pos {q : orbitQuotient (jordan hx ε)} (hb : (orb q).val 0 1 ≠ 0) :
    0 < ε * (orb q).val 0 1 := by
  induction q using Quotient.inductionOn with
  | h g =>
    have h := conjugate (ε := ε) hx g⁻¹
    rw [inv_inv] at h
    change (g⁻¹ * jordan hx ε * g).val 0 1 ≠ 0 at hb
    change 0 < ε * (g⁻¹ * jordan hx ε * g).val 0 1
    simp [h] at hb ⊢
    rw [← mul_assoc, ← sq, he, one_mul]
    exact sq_pos_of_ne_zero hb.2

/-- Subtract half the trace and take the logarithm of the signed upper entry.
The chart identities apply on the locus with nonzero upper entry. -/
def chart (q : orbitQuotient (jordan hx ε)) : ℝ × ℝ :=
  ((orb q).val 0 0 - x, Real.log (ε * (orb q).val 0 1))

theorem chart_measurable (hx : x ^ 2 = 1) (ε : ℝ) :
    Measurable (chart (hx := hx) (ε := ε)) := by
  have h := orb_continuous hx ε
  unfold chart
  fun_prop

private theorem shift_top (δ : SL(2, ℝ)) (t : ℝ) :
    ((RealPlane.shift t)⁻¹ * δ * RealPlane.shift t).val 0 0 = δ.val 0 0 ∧
    ((RealPlane.shift t)⁻¹ * δ * RealPlane.shift t).val 0 1 = Real.exp t * δ.val 0 1 := by
  have h : Real.exp (t/2) * Real.exp (-(t/2)) = 1 := by rw [← Real.exp_add]; simp
  have hs : Real.exp (t/2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add, add_halves]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  simp [RealPlane.shift, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  constructor
  · linear_combination δ.val 0 0 * h
  · linear_combination δ.val 0 1 * hs

private theorem lower_top (δ : SL(2, ℝ)) (s : ℝ) :
    ((lowerUnipotent s)⁻¹ * δ * lowerUnipotent s).val 0 0 = δ.val 0 0 + s * δ.val 0 1 ∧
    ((lowerUnipotent s)⁻¹ * δ * lowerUnipotent s).val 0 1 = δ.val 0 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  simp [lowerUnipotent, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

include he in
theorem chart_shift {q : orbitQuotient (jordan hx ε)} (hb : (orb q).val 0 1 ≠ 0) (t : ℝ) :
    chart (rightTranslate _ (RealPlane.shift t) q) = (0,t) + chart q := by
  have hp := height_pos he hb
  rw [chart, orb_right, (shift_top _ _).1, (shift_top _ _).2, mul_left_comm ε,
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
  simp [chart]

include he in
theorem chart_shear {q : orbitQuotient (jordan hx ε)} (hb : (orb q).val 0 1 ≠ 0) (s : ℝ) :
    chart (rightTranslate _ (lowerUnipotent (ε * s)) q) = shear s (chart q) := by
  have hp := height_pos he hb
  rw [chart, orb_right, (lower_top _ _).1, (lower_top _ _).2]
  simp [chart, shear, Real.exp_log hp]
  ring

/-- A continuous section of the upper-entry chart. -/
def chartLift (hx : x ^ 2 = 1) (ε : ℝ) (p : ℝ × ℝ) : orbitQuotient (jordan hx ε) :=
  leftQuotientMap (orbitCentralizer (jordan hx ε))
    (RealPlane.shift p.2 * lowerUnipotent (p.1 / (Real.exp p.2 * ε)))

include he in
theorem chartLift_continuous (hx : x ^ 2 = 1) : Continuous (chartLift hx ε) := by
  have hε : ε ≠ 0 := by rintro rfl; norm_num at he
  have ht : Continuous RealPlane.shift := by
    apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.continuous_iff.mpr
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  apply (leftQuotient_isOpenQuotientMap (orbitCentralizer (jordan hx ε))).continuous.comp
  exact (ht.comp continuous_snd).mul (lowerUnipotent_continuous.comp
    (continuous_fst.div (continuous_snd.rexp.mul continuous_const)
      (fun p => mul_ne_zero (Real.exp_pos _).ne' hε)))

include he in
theorem chartLift_top (hx : x ^ 2 = 1) (p : ℝ × ℝ) :
    (orb (chartLift hx ε p)).val 0 0 = x + p.1 ∧
    (orb (chartLift hx ε p)).val 0 1 = ε * Real.exp p.2 := by
  have hε : ε ≠ 0 := by rintro rfl; norm_num at he
  let q : orbitQuotient (jordan hx ε) := leftQuotientMap _ (RealPlane.shift p.2)
  change (orb (rightTranslate _ (lowerUnipotent (p.1 / (Real.exp p.2 * ε))) q)).val 0 0 = _ ∧
    (orb (rightTranslate _ (lowerUnipotent (p.1 / (Real.exp p.2 * ε))) q)).val 0 1 = _
  have ht : (orb q).val 0 0 = x ∧ (orb q).val 0 1 = Real.exp p.2 * ε :=
    shift_top (jordan hx ε) p.2
  rw [orb_right, (lower_top _ _).1, (lower_top _ _).2, ht.1, ht.2,
    div_mul_cancel₀ _ (mul_ne_zero (Real.exp_pos _).ne' hε), mul_comm ε]
  exact ⟨rfl, rfl⟩

include he in
theorem chart_chartLift (hx : x ^ 2 = 1) (p : ℝ × ℝ) : chart (chartLift hx ε p) = p := by
  rw [chart, (chartLift_top he hx p).1, (chartLift_top he hx p).2, ← mul_assoc, ← sq, he]
  simp

lemma eq_of_trace_top {δ δ' : SL(2, ℝ)} (h : δ.val.trace = δ'.val.trace)
    (ha : δ.val 0 0 = δ'.val 0 0) (hb : δ.val 0 1 = δ'.val 0 1) (hn : δ'.val 0 1 ≠ 0) :
    δ = δ' := by
  simp only [Matrix.trace_fin_two, ha, add_right_inj] at h
  have hd := δ.property.trans δ'.property.symm
  rw [Matrix.det_fin_two, ha, hb, h, Matrix.det_fin_two, sub_right_inj] at hd
  have hc := mul_left_cancel₀ hn hd
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

include he in
theorem chartLift_chart {q : orbitQuotient (jordan hx ε)} (hb : (orb q).val 0 1 ≠ 0) :
    chartLift hx ε (chart q) = q := by
  apply orb_injective hx ε
  refine eq_of_trace_top ((orb_trace_sign he _).1.trans (orb_trace_sign he q).1.symm) ?_ ?_ hb
  · rw [(chartLift_top he hx _).1]
    simp [chart]
  · rw [(chartLift_top he hx _).2, chart, Real.exp_log (height_pos he hb), ← mul_assoc, ← sq, he,
      one_mul]

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
