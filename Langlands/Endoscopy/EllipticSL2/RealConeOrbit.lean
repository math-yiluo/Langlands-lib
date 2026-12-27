import Langlands.Endoscopy.EllipticSL2.RealCone

/-! # The two noncentral conjugacy classes over a real central trace -/

noncomputable section
open scoped MatrixGroups
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
set_option autoImplicit false

variable {x ε : ℝ} (hx : x ^ 2 = 1) (he : ε ^ 2 = 1)

/-- Jordan representative with prescribed sign of the upper-right entry. -/
def jordan (hx : x ^ 2 = 1) (ε : ℝ) : SL(2, ℝ) :=
  ⟨!![x, ε; 0, x], by simp [Matrix.det_fin_two, ← sq, hx]⟩

theorem conjugate (g : SL(2, ℝ)) :
    (g * jordan hx ε * g⁻¹).val =
      !![x - ε * g.val 0 0 * g.val 1 0, ε * g.val 0 0 ^ 2;
         -ε * g.val 1 0 ^ 2, x + ε * g.val 0 0 * g.val 1 0] := by
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jordan, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination x * hd
  · ring
  · ring
  · linear_combination x * hd

private theorem factor_two {B C X : ℝ} (hp : 0 < B + C) (h : B * C = X ^ 2) :
    ∃ u w : ℝ, u ^ 2 = B ∧ w ^ 2 = C ∧ u * w = X := by
  rcases lt_or_ge 0 B with hb | hb
  · let u := Real.sqrt B
    have hu : u ^ 2 = B := Real.sq_sqrt hb.le
    have hn : u ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    refine ⟨u, X / u, hu, ?_, mul_div_cancel₀ _ hn⟩
    rw [div_pow, hu, ← h, mul_div_cancel_left₀ _ hb.ne']
  · have hc : 0 < C := by linarith
    let w := Real.sqrt C
    have hw : w ^ 2 = C := Real.sq_sqrt hc.le
    have hn : w ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    refine ⟨X / w, w, ?_, hw, div_mul_cancel₀ _ hn⟩
    rw [div_pow, hw, ← h, mul_div_cancel_right₀ _ hc.ne']

private theorem first_column {u w : ℝ} (h : 0 < u ^ 2 + w ^ 2) :
    ∃ g : SL(2, ℝ), g.val 0 0 = u ∧ g.val 1 0 = w := by
  let D := u ^ 2 + w ^ 2
  refine ⟨⟨!![u, -w / D; w, u / D], ?_⟩, rfl, rfl⟩
  rw [Matrix.det_fin_two]
  change u * (u / D) - (-w / D) * w = 1
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← sub_div, neg_mul, sub_neg_eq_add, ← sq, ← sq]
  exact div_self h.ne'

include he in
theorem isConj_iff_trace_sign (δ : SL(2, ℝ)) :
    IsConj (jordan hx ε) δ ↔
      δ.val.trace = 2 * x ∧ 0 < ε * (δ.val 0 1 - δ.val 1 0) := by
  constructor
  · intro hc
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    rw [conjugate hx]
    constructor
    · simp [Matrix.trace, Fin.sum_univ_two]
      ring
    · change 0 < ε * (ε * g.val 0 0 ^ 2 - -ε * g.val 1 0 ^ 2)
      rw [neg_mul, sub_neg_eq_add, ← mul_add, ← mul_assoc, ← sq, he, one_mul]
      by_contra! h
      have hu : g.val 0 0 = 0 := by nlinarith [sq_nonneg (g.val 1 0)]
      have hw : g.val 1 0 = 0 := by nlinarith [sq_nonneg (g.val 0 0)]
      have hd := g.property
      rw [Matrix.det_fin_two, hu, hw] at hd
      norm_num at hd
  · rintro ⟨ht,hp⟩
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
    have hd := δ.property
    rw [Matrix.det_fin_two] at hd
    have h : δ.val 0 1 * δ.val 1 0 = -(x - δ.val 0 0) ^ 2 := by
      linear_combination δ.val 0 0 * ht - hd + hx
    have h' : ε * δ.val 0 1 * (-ε * δ.val 1 0) = (ε * (x - δ.val 0 0)) ^ 2 := by
      linear_combination -ε ^ 2 * h
    rw [mul_sub, sub_eq_add_neg, ← neg_mul] at hp
    obtain ⟨u,w,hu,hw,huw⟩ := factor_two hp h'
    obtain ⟨g,hg,hg'⟩ := first_column (show 0 < u ^ 2 + w ^ 2 by rwa [hu, hw])
    refine isConj_iff.mpr ⟨g, Subtype.ext ?_⟩
    rw [conjugate hx, hg, hg', hu, hw, mul_assoc ε u, huw,
      ← mul_assoc ε ε, ← sq, he, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination δ.val 0 1 * he
    · linear_combination δ.val 1 0 * he
    · linear_combination -ht

include he in
theorem point_isConj (y : ℝ × ℝ) (hy : y ≠ 0) :
    IsConj (jordan hx ε) (point hx he y) := by
  have hr : 0 < radius y := by
    apply Real.sqrt_pos.mpr
    by_contra! h
    exact hy (Prod.ext (by nlinarith [sq_nonneg y.2] : y.1 = 0)
      (by nlinarith [sq_nonneg y.1] : y.2 = 0))
  rw [isConj_iff_trace_sign hx he]
  constructor
  · simp [Matrix.trace, point, Fin.sum_univ_two]
    ring
  · change 0 < ε * (y.2 + ε * radius y - (y.2 - ε * radius y))
    convert mul_pos (by norm_num : (0 : ℝ) < 2) hr using 1
    linear_combination 2 * radius y * he

include he in
theorem orbit_eq (δ : SL(2, ℝ)) :
    IsConj (jordan hx ε) δ ↔ ∃ y : ℝ × ℝ, y ≠ 0 ∧ point hx he y = δ := by
  constructor
  · intro h
    obtain ⟨ht,hp⟩ := (isConj_iff_trace_sign hx he δ).mp h
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
    have hd := δ.property
    rw [Matrix.det_fin_two] at hd
    let y : ℝ × ℝ := (δ.val 0 0 - x, (δ.val 0 1 + δ.val 1 0) / 2)
    have hr : radius y = ε * (δ.val 0 1 - δ.val 1 0) / 2 := by
      unfold radius
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      dsimp [y]
      linear_combination (δ.val 0 0 * ht - hd + hx) -
        (δ.val 0 1 - δ.val 1 0) ^ 2 / 4 * he
    have hy : y ≠ 0 := by
      intro h0
      have hr' : 0 < radius y := hr.symm ▸ half_pos hp
      simp [h0, radius] at hr'
    have hε : ε * radius y = (δ.val 0 1 - δ.val 1 0) / 2 := by
      rw [hr]
      linear_combination (δ.val 0 1 - δ.val 1 0) / 2 * he
    refine ⟨y,hy,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [point, hε, show y.1 = δ.val 0 0 - x from rfl,
      show y.2 = (δ.val 0 1 + δ.val 1 0) / 2 from rfl]
    · ring
    · ring
    · linear_combination -ht
  · rintro ⟨y,hy,rfl⟩
    exact point_isConj hx he y hy

include he in
theorem ae_isConj : ∀ᵐ y ∂volume, IsConj (jordan hx ε) (point hx he y) := by
  filter_upwards [volume.ae_ne (0 : ℝ × ℝ)] with y hy using point_isConj hx he y hy

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
