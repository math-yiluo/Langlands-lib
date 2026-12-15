import Langlands.Covering.KazhdanPatterson.KPArchSplitQuotient
import Langlands.Covering.KazhdanPatterson.KPArchHalfTransfer
import Langlands.BaseChange.WeylDiscriminantEigenvalues

/-! # Weyl normalization of the shear in a split conjugacy orbit -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped Matrix.Norms.Operator Real
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration Langlands.GeneralLinear
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
variable {a b : 𝕜ˣ}

/-- Multiplier of the shear parameter when the orbit through a diagonal element
is written in normalized triangular coordinates. -/
def splitScale (a b : 𝕜ˣ) : 𝕜 :=
  ((a : 𝕜) - b) / (√(‖(a : 𝕜)‖ * ‖(b : 𝕜)‖) : 𝕜)

theorem splitScale_ne (hab : a ≠ b) : splitScale a b ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr (fun h => hab (Units.ext h))) ?_
  exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mul_pos (norm_pos_iff.mpr a.ne_zero) (norm_pos_iff.mpr b.ne_zero))).ne'

theorem triangle_zero_diag (a b : 𝕜ˣ) : triangle a b 0 = Iwasawa.diagonalUnits ![a,b] := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangle_val, Iwasawa.diagonalUnits_val]

theorem triangle_zero_pow (a b : 𝕜ˣ) (n : ℕ) :
    triangle a b 0 ^ n = triangle (a ^ n) (b ^ n) 0 := by
  rw [triangle_zero_diag, triangle_zero_diag, ← map_pow]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem shear_conj_diagonal (a b : 𝕜ˣ) (z : 𝕜) :
    (shear z)⁻¹ * triangle a b 0 * shear z = triangle a b (splitScale a b * z) := by
  have hs : (shear z)⁻¹ = shear (-z) := inv_eq_of_mul_eq_one_right (by rw [← shear_add]; simp)
  have hn : (√(‖(a : 𝕜)‖ * ‖(b : 𝕜)‖) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (mul_pos (norm_pos_iff.mpr a.ne_zero) (norm_pos_iff.mpr b.ne_zero))).ne'
  rw [hs]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Units.val_mul, triangle_val, splitScale, ← mul_assoc, mul_div_cancel₀ _ hn] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, shear_val, Matrix.transvection]
  ring

theorem norm_weyl_triangle (a b : 𝕜ˣ) :
    ‖weylDiscriminant (triangle a b 0)‖ = ‖splitScale a b‖ ^ 2 := by
  have hd : (Finset.univ : Finset (Fin 2)).offDiag = {(0,1), (1,0)} := by decide
  rw [triangle_zero_diag, weylDiscriminant_diagonalUnits, hd]
  have he : (1 - (a : 𝕜) / b) * (1 - (b : 𝕜) / a) =
      -(((a : 𝕜) - b) ^ 2 / ((a : 𝕜) * b)) := by
    field_simp [a.ne_zero, b.ne_zero]
    ring
  simp only [splitScale, norm_div, RCLike.norm_ofReal, div_pow, sq_abs,
    Real.sq_sqrt (show 0 ≤ ‖(a : 𝕜)‖ * ‖(b : 𝕜)‖ by positivity)]
  simp [he, norm_div, norm_mul, norm_pow]

theorem sqrt_weyl_split (g p : G) (h : p⁻¹ * g * p = triangle a b 0) (d : ℕ) :
    √(‖weylDiscriminant g‖ ^ d) = ‖splitScale a b‖ ^ d := by
  have he := weylDiscriminant_conj p⁻¹ g
  rw [inv_inv, h] at he
  rw [← he, norm_weyl_triangle, ← pow_mul, Nat.mul_comm, pow_mul, Real.sqrt_sq (by positivity)]

/-- Test symmetry needed to remove the compact variable and the phase of the shear. -/
def SliceInvariant (f : G → ℂ) : Prop :=
  ∀ (a b : 𝕜ˣ) (z w : 𝕜), ‖z‖ = ‖w‖ → ∀ k : U,
    f ((Unitary.toUnits k)⁻¹ * triangle a b z * Unitary.toUnits k) = f (triangle a b w)

private theorem trace_gram (g : G) : (g.val * star g.val).trace = ((excess g + 2 : ℝ) : 𝕜) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
    excess, sub_add_cancel, RCLike.ofReal_add, RCLike.ofReal_pow]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (RCLike.mul_conj _) (RCLike.mul_conj _))
    (congrArg₂ (· + ·) (RCLike.mul_conj _) (RCLike.mul_conj _))

theorem excess_unitary_conj (k : U) (g : G) :
    excess ((Unitary.toUnits k)⁻¹ * g * Unitary.toUnits k) = excess g := by
  let t : G := Unitary.toUnits k
  have h : star t.val = (t⁻¹).val := rfl
  have h' : star (t⁻¹).val = t.val := by rw [← h, star_star]
  apply add_right_cancel (b := (2 : ℝ))
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← trace_gram, ← trace_gram]
  simp only [Units.val_mul, star_mul, show Unitary.toUnits k = t from rfl, h, h', mul_assoc,
    ← Matrix.mul_assoc t.val (t⁻¹).val, Units.mul_inv, one_mul]
  simpa only [mul_assoc] using Matrix.trace_units_conj' t (g.val * star g.val)

theorem realTrace_inv_conj (u g : G) : realTrace (u⁻¹ * g * u) = realTrace g := by
  have h := Matrix.trace_units_conj' (project u) (project g).val
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
  unfold realTrace
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, h]

private theorem slice_criteria {f : G → ℂ} (hf : ∀ g h : G, radius g = radius h →
    excess (project g) = excess (project h) → realTrace g = realTrace h → f g = f h) :
    SliceInvariant f := by
  intro a b z w hz k
  apply hf
  · rw [radius_mul, radius_mul, mul_right_comm, ← radius_mul, inv_mul_cancel, radius_one,
      one_mul, radius_triangle, radius_triangle]
  · rw [map_mul, map_mul, map_inv, project_unitary, excess_unitary_conj, excess_triangle,
      excess_triangle, hz]
  · rw [realTrace_inv_conj]
    simp only [realTrace, project_val, Matrix.smul_apply, radius_triangle, triangle_val]
    rfl

theorem sliceInvariant_of_bi {f : G → ℂ}
    (hf : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) :
    SliceInvariant f := by
  apply slice_criteria
  intro g h h₁ h₂ _
  rw [eq_profile hf g, eq_profile hf h, h₁, h₂]

theorem sliceInvariant_radialTransfer (n : ℕ) (f : G → ℂ) : SliceInvariant (radialTransfer n f) := by
  apply slice_criteria
  intro g h h₁ h₂ _
  simp only [radialTransfer, radialRep, distanceParam, h₁, h₂]

theorem sliceInvariant_halfTransfer (f : G → ℂ) : SliceInvariant (halfTransfer f) := by
  apply slice_criteria
  intro g h h₁ h₂ h₃
  simp only [halfTransfer, lengthParam, radialRep, distanceParam, h₁, h₂, h₃]

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (e : E ≃ₜ* (Matrix (Fin 2) (Fin 2) 𝕜)ˣ) (x : E) (p : (Matrix (Fin 2) (Fin 2) 𝕜)ˣ)
  (hx : p⁻¹ * e x * p = triangle a b 0)
local notation "H" => twistedCentralizer (MonoidHom.id E) x

private theorem conj_pow' (g u : G) (m : ℕ) : (u⁻¹ * g * u) ^ m = u⁻¹ * g ^ m * u := by
  simpa only [inv_inv] using (conj_pow (a := u⁻¹) (b := g) (i := m))

include hx in
omit [IsTopologicalGroup E] in
theorem split_power_diagonal (m : ℕ) :
    p⁻¹ * e x ^ m * p = triangle (a ^ m) (b ^ m) 0 := by
  rw [← conj_pow', hx, triangle_zero_pow]

include hx in
omit [IsTopologicalGroup E] in
private theorem split_slice_eval (m : ℕ) {f : G → ℂ} (hs : SliceInvariant f)
    (z : 𝕜) (k : U) :
    twistedOrbitFunction (MonoidHom.id E) x (fun g => f (e g ^ m))
        (leftQuotientMap H (e.symm (p * (shear z * Unitary.toUnits k)))) =
      f (triangle (a ^ m) (b ^ m) (‖splitScale (a ^ m) (b ^ m)‖ • z)) := by
  let u := p * (shear z * Unitary.toUnits k)
  change f (e ((e.symm u)⁻¹ * x * e.symm u) ^ m) = _
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply, conj_pow']
  have he : u⁻¹ * e x ^ m * u = (Unitary.toUnits k)⁻¹ *
      ((shear z)⁻¹ * (p⁻¹ * e x ^ m * p) * shear z) * Unitary.toUnits k := by
    unfold u
    group
  rw [he, split_power_diagonal e x p hx, shear_conj_diagonal]
  apply hs
  rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_norm]

include hx in
/-- All regular powers on the root centralizer quotient share a common scalar after
Weyl normalization. -/
theorem split_power_orbital [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hab : a ≠ b)
    (ν : Measure (LeftQuotient H)) [ν.Regular]
    (hi : ∀ y, MeasurePreserving (rightTranslate H y) ν ν) (η : Measure 𝕜) [η.IsAddHaarMeasure] :
    ∃ c : ℝ, ∀ (m : ℕ), a ^ m ≠ b ^ m → ∀ (f : G → ℂ), Continuous f → SliceInvariant f →
      √(‖weylDiscriminant (e x ^ m)‖ ^ Module.finrank ℝ 𝕜) •
          orbitalIntegral x ν (fun g => f (e g ^ m)) =
        c • (∫ z, f (triangle (a ^ m) (b ^ m) z) ∂η) := by
  obtain ⟨c,hc⟩ := integral_splitQuotient e x p hx hab ν hi η
  refine ⟨c, fun m hm f hf hs => ?_⟩
  have ht : Continuous (twistedOrbitFunction (MonoidHom.id E) x (fun g => f (e g ^ m))) := by
    apply continuous_quot_lift
    exact hf.comp ((e.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)).pow m)
  let r := ‖splitScale (a ^ m) (b ^ m)‖
  have hr : 0 < r := norm_pos_iff.mpr (splitScale_ne hm)
  have he : (∫ z, f (triangle (a ^ m) (b ^ m) (r • z)) ∂η) =
      (r ^ Module.finrank ℝ 𝕜)⁻¹ • ∫ z, f (triangle (a ^ m) (b ^ m) z) ∂η :=
    integral_comp_smul_of_nonneg η (fun z => f (triangle (a ^ m) (b ^ m) z)) r (hR := hr.le)
  rw [sqrt_weyl_split _ p (split_power_diagonal e x p hx m), orbitalIntegral,
    twistedOrbitalIntegral, hc _ ht _ (split_slice_eval e x p hx m hs), he,
    smul_comm _ c, smul_inv_smul₀ (pow_ne_zero _ hr.ne')]

end Langlands.KazhdanPatterson.KPArchRadial
