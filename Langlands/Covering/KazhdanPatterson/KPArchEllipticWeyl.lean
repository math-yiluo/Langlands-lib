import Langlands.Covering.KazhdanPatterson.KPArchEllipticQuotient
import Langlands.Covering.KazhdanPatterson.KPArchSplitWeyl
import Langlands.Covering.KazhdanPatterson.KPArchPolarConjugation
import Langlands.Shimura.Unitary.HarrisRankTwoWeylDiscriminant

/-! # Weyl normalization in real elliptic coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Matrix.Norms.Operator Real
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange TraceFormula QuotientIntegration _root_.MeasureTheory Real
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "A" => ellipticFrames
local notation "U" => Matrix.unitaryGroup (Fin 2) ℝ

/-- Lower endpoint of the absolute skew variable at fixed normalized trace. -/
def ellipticEndpoint (g : G) : ℝ := √(4 - realTrace g ^ 2)

theorem IsComplexScalar.det_pos {g : G} (h : IsComplexScalar g) : 0 < g.val.det := by
  apply lt_of_le_of_ne _ (Matrix.GeneralLinearGroup.det_ne_zero g).symm
  rw [Matrix.det_fin_two, h.1, h.2]
  nlinarith [sq_nonneg (g.val 1 1), sq_nonneg (g.val 1 0)]

theorem IsComplexScalar.square {g : G} (h : IsComplexScalar g) : IsComplexScalar (g ^ 2) := by
  simp [IsComplexScalar, sq, Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2, mul_comm, add_comm]

theorem IsComplexScalar.gap_eq {g : G} (h : IsComplexScalar g) :
    4 - realTrace g ^ 2 = (2 * (radius g)⁻¹ * g.val 0 1) ^ 2 := by
  have hr := radius_sq_pos_det h.det_pos
  have hn := (radius_pos g).ne'
  have he : g.val 1 0 = -g.val 0 1 := by rw [h.2, neg_neg]
  rw [Matrix.det_fin_two, h.1, he] at hr
  rw [realTrace_eq, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, h.1]
  field_simp
  nlinarith

theorem IsComplexScalar.trace_lt {g : G} (h : IsComplexScalar g) (hn : g.val 0 1 ≠ 0) :
    realTrace g ^ 2 < 4 := by
  rw [← sub_pos, h.gap_eq]
  exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero (radius_pos g).ne')) hn)

theorem weyl_ellipticEndpoint {g : G} (hd : 0 < g.val.det) (ht : realTrace g ^ 2 ≤ 4) :
    √‖weylDiscriminant g‖ = ellipticEndpoint g := by
  have he : weylDiscriminant g = 4 - realTrace g ^ 2 := by
    rw [weylDiscriminant_fin_two, realTrace_eq, ← div_eq_inv_mul, div_pow, radius_sq_pos_det hd]
  rw [he, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht), ellipticEndpoint]

private theorem frame_skew_raw {g : G} (h : IsComplexScalar g) (z : A) :
    realSkew ((frameMatrix z)⁻¹ * g * frameMatrix z) =
      (2 * (radius g)⁻¹ * g.val 0 1) * ellipticHeight z.val * (|z.val.1| / z.val.1) := by
  have hz : z.val.1 ≠ 0 := z.property
  have he : g.val 1 0 = -g.val 0 1 := by rw [h.2, neg_neg]
  have hr : radius ((frameMatrix z)⁻¹ * g * frameMatrix z) = radius g := by
    rw [radius_mul, radius_mul, mul_right_comm, ← radius_mul, inv_mul_cancel, radius_one, one_mul]
  have eh : ellipticHeight z.val = (z.val.1 ^ 2 + |z.val.1|⁻¹ ^ 2 + z.val.2 ^ 2) / 2 := by
    rw [ellipticHeight, ellipticShift, inv_pow, sq_abs]
    field_simp
    ring
  let y := (frameMatrix z)⁻¹ * g * frameMatrix z
  change (project y).val 0 1 - (project y).val 1 0 = _
  unfold y
  simp only [project_val, hr, Units.val_mul, frameMatrix_inv, frameMatrix_val, eh]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, h.1, he]
  simp
  field_simp
  ring_nf
  rw [sq_abs]
  ring

theorem frame_skew_sq {g : G} (h : IsComplexScalar g) (z : A) :
    realSkew ((frameMatrix z)⁻¹ * g * frameMatrix z) ^ 2 =
      (ellipticEndpoint g * ellipticHeight z.val) ^ 2 := by
  have hz : z.val.1 ≠ 0 := z.property
  rw [frame_skew_raw h, mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hz), mul_one,
    ellipticEndpoint, h.gap_eq, mul_pow, mul_pow (√_), Real.sq_sqrt (sq_nonneg _)]

private theorem det_frame {g : G} (h : IsComplexScalar g) (z : A) :
    0 < ((frameMatrix z)⁻¹ * g * frameMatrix z).val.det := by
  simpa only [inv_inv, det_conj] using
    (show 0 < ((frameMatrix z)⁻¹ * g * ((frameMatrix z)⁻¹)⁻¹).val.det by rw [det_conj]; exact h.det_pos)

private theorem radius_frame (g : G) (z : A) :
    radius ((frameMatrix z)⁻¹ * g * frameMatrix z) = radius g := by
  rw [radius_mul, radius_mul, mul_right_comm, ← radius_mul, inv_mul_cancel, radius_one, one_mul]

private theorem frame_profile {g : G} (h : IsComplexScalar g) {f : G → ℂ}
    (hs : ∀ (k l : U) y, f (Unitary.toUnits k * y * Unitary.toUnits l) = f y) (z : A) :
    f ((frameMatrix z)⁻¹ * g * frameMatrix z) = profile f (log (radius g))
      ((ellipticEndpoint g * ellipticHeight z.val) ^ 2 + realTrace g ^ 2 - 4) := by
  rw [eq_profile hs, radius_frame]
  congr 1
  have he := lengthParam_sq ((frameMatrix z)⁻¹ * g * frameMatrix z)
  rw [lengthParam_polar rfl _ (det_project_pos (det_frame h z)), polarLength,
    Real.sq_sqrt (by positivity), realTrace_inv_conj, frame_skew_sq h] at he
  linarith

private theorem frame_half {g : G} (h : IsComplexScalar g) (f : G → ℂ) (z : A) :
    halfTransfer f ((frameMatrix z)⁻¹ * g ^ 2 * frameMatrix z) =
      halfProfile (profile f (log (radius g))) (realTrace g ^ 2 - 2)
        (ellipticEndpoint (g ^ 2) * ellipticHeight z.val) := by
  have he : (2 : ℝ)⁻¹ * log (radius (g ^ 2)) = log (radius g) := by
    rw [sq, radius_mul, Real.log_mul (radius_pos g).ne' (radius_pos g).ne']
    ring
  rw [halfTransfer_polar rfl f _ (det_project_pos (det_frame h.square z)),
    realTrace_inv_conj, radius_frame, he, realTrace_sq h.det_pos]
  simp only [halfProfile, halfWeight, polarLength, frame_skew_sq h.square]

private theorem continuous_fixed_profile {f : G → ℂ} (hf : Continuous f) (s : ℝ) :
    Continuous (profile f s) := by
  have he : Continuous (fun t : ℝ => (s, shear (√t : ℝ))) :=
    continuous_const.prodMk (continuous_shear.comp continuous_id.sqrt)
  exact hf.comp (continuous_dilate.comp he)

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (e : E ≃ₜ* G) (x : E) (p : G)
local notation "H" => twistedCentralizer (MonoidHom.id E) x
local notation "y₀" => p⁻¹ * e x * p

omit [IsTopologicalGroup E] in
private theorem eval_frame (m : ℕ) (f : G → ℂ) (z : A) :
    twistedOrbitFunction (MonoidHom.id E) x (fun g => f (e g ^ m)) (ellipticCoset e x p z) =
      f ((frameMatrix z)⁻¹ * (y₀) ^ m * frameMatrix z) := by
  let u := p * frameMatrix z
  change f (e ((e.symm u)⁻¹ * x * e.symm u) ^ m) = _
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply,
    show u⁻¹ * e x * u = (frameMatrix z)⁻¹ * (y₀) * frameMatrix z by unfold u; group]
  exact congrArg f (by simpa only [inv_inv] using
    (conj_pow (a := (frameMatrix z)⁻¹) (b := (y₀)) (i := m)))

private theorem continuous_frame_orbit (m : ℕ) {f : G → ℂ} (hf : Continuous f) :
    Continuous (twistedOrbitFunction (MonoidHom.id E) x (fun g => f (e g ^ m))) := by
  apply continuous_quot_lift
  exact hf.comp ((e.continuous.comp ((continuous_id.inv.mul continuous_const).mul continuous_id)).pow m)

/-- The real elliptic orbital identity on a common centralizer quotient. -/
theorem elliptic_square_orbital (hx : IsComplexScalar (y₀)) (hn : (y₀).val 0 1 ≠ 0)
    (ht : realTrace (e x) ≠ 0) (ν : Measure (LeftQuotient H)) [ν.Regular]
    (hi : ∀ g, MeasurePreserving (rightTranslate H g) ν ν)
    {f : G → ℂ} (hf : Continuous f)
    (hs : ∀ (k l : U) y, f (Unitary.toUnits k * y * Unitary.toUnits l) = f y) :
    √‖weylDiscriminant (e x)‖ • orbitalIntegral x ν (fun g => f (e g)) =
      √‖weylDiscriminant (e x ^ 2)‖ • orbitalIntegral x ν (fun g => halfTransfer f (e g ^ 2)) := by
  obtain ⟨c,hc⟩ := integral_ellipticQuotient e x p hx hn ν hi
  have ha := hx.trace_lt hn
  have ht' : realTrace (y₀) ≠ 0 := by rwa [realTrace_inv_conj]
  have hb : realTrace ((y₀) ^ 2) ^ 2 < 4 := by
    rw [realTrace_sq hx.det_pos]
    nlinarith [mul_pos (sq_pos_of_ne_zero ht') (sub_pos.mpr ha)]
  have hm := continuous_fixed_profile hf (log (radius (y₀)))
  have h₁ := hc _ (continuous_frame_orbit e x 1 hf)
    (fun u => profile f (log (radius (y₀))) (u ^ 2 + realTrace (y₀) ^ 2 - 4))
    (ellipticEndpoint (y₀)) (Real.sqrt_pos.mpr (sub_pos.mpr ha))
    (hm.measurable.comp (by fun_prop)) (fun z _ => by
      rw [eval_frame, pow_one, frame_profile hx hs])
  have hφ : Measurable (halfProfile (profile f (log (radius (y₀)))) (realTrace (y₀) ^ 2 - 2)) := by
    unfold halfProfile halfWeight polarLength
    fun_prop
  have h₂ := hc _ (continuous_frame_orbit e x 2 (continuous_halfTransfer hf))
    _ (ellipticEndpoint ((y₀) ^ 2)) (Real.sqrt_pos.mpr (sub_pos.mpr hb)) hφ
    (fun z _ => by rw [eval_frame, frame_half hx])
  simp only [pow_one] at h₁
  have hw₁ : weylDiscriminant (e x) = weylDiscriminant (y₀) := by
    simpa only [inv_inv] using (weylDiscriminant_conj p⁻¹ (e x)).symm
  have hw₂ : weylDiscriminant (e x ^ 2) = weylDiscriminant ((y₀) ^ 2) := by
    rw [show (y₀) ^ 2 = p⁻¹ * e x ^ 2 * p by rw [sq, sq]; group]
    simpa only [inv_inv] using (weylDiscriminant_conj p⁻¹ (e x ^ 2)).symm
  rw [hw₁, hw₂, weyl_ellipticEndpoint hx.det_pos ha.le, weyl_ellipticEndpoint hx.square.det_pos hb.le,
    orbitalIntegral, orbitalIntegral, twistedOrbitalIntegral, twistedOrbitalIntegral, h₁, h₂,
    ellipticEndpoint, ellipticEndpoint, realTrace_sq hx.det_pos, halfProfile_elliptic _ ha.le]

end Langlands.KazhdanPatterson.KPArchRadial
