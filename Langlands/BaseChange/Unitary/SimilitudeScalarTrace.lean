import Langlands.BaseChange.Unitary.SimilitudeTraceAverage
import Langlands.Analysis.SphericalIntegratedAction
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Scalar character coefficients of a translated trace -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.BaseChange.Unitary

open MeasureTheory Function Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

variable {X Y H : Type} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X]
  [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y] [T2Space Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure X) [μ.IsHaarMeasure] (p : X →ₜ* Y) (R : C_c(X, ℂ) → H →L[ℂ] H)

/-- The matrix coefficients of the translates are determined by translating
continuous weights on the compact scalar quotient. -/
structure ScalarTraceFamily where
  π : X →* H →L[ℂ] H
  isometry : ∀ x v, ‖π x v‖ = ‖v‖
  continuous : ∀ v, Continuous (fun x => π x v)
  surj : Surjective p
  weight : ∀ u v : H, ∃ q : C(Y, ℂ), ∀ (h : C_c(X, ℂ)) (x : X),
    inner ℂ u (π x (R h v)) = ∫ s, h s * q (p x * p s) ∂μ

namespace ScalarTraceFamily
variable {μ p R} (A : ScalarTraceFamily μ p R) (h : C_c(X, ℂ))

omit [BorelSpace X] [T2Space X] [μ.IsHaarMeasure] in
/-- The translated trace descends to the scalar quotient. -/
theorem exists_trace (ht : IsTraceClass (R h)) :
    ∃ t : C(Y, ℂ), ∀ x, t (p x) = operatorTrace ((A.π x).comp (R h)) := by
  have hq : IsOpenQuotientMap p := ⟨A.surj, p.continuous,
    p.toMonoidHom.isOpenMap_of_sigmaCompact A.surj p.continuous⟩
  let t : C(X, ℂ) := ⟨_, continuous_translatedTrace (R h) A.π A.isometry A.continuous ht⟩
  let r : C(X, Y) := ⟨p, p.continuous⟩
  have hr : Topology.IsQuotientMap r := hq.isQuotientMap
  have hf : Function.FactorsThrough t r := by
    intro x y he
    change p x = p y at he
    have heq : (A.π x).comp (R h) = (A.π y).comp (R h) := by
      refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
      obtain ⟨q, hq⟩ := A.weight u v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hq, hq, he]
    exact congrArg operatorTrace heq
  exact ⟨hr.lift t hf, fun s => DFunLike.congr_fun (hr.lift_comp t hf) s⟩

variable [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [ν.IsHaarMeasure]

omit [CompactSpace Y] [T2Space Y] in
private theorem translate_character (χ : Y →ₜ* Circle) (q : C(Y, ℂ)) (y : Y) :
    (∫ z, star (χ z : ℂ) * q (z * y) ∂ν) = (χ y : ℂ) * ∫ z, star (χ z : ℂ) * q z ∂ν := by
  rw [← integral_mul_left_eq_self (fun z => star (χ z : ℂ) * q z) y, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [mul_comm z y, map_mul χ, Circle.coe_mul, star_mul]
  symm
  calc
    _ = star (χ z : ℂ) * (star (χ y : ℂ) * (χ y : ℂ)) * q (y * z) := by ring
    _ = _ := by
      rw [show star (χ y : ℂ) = ((χ y)⁻¹ : Circle) by exact (Circle.coe_inv_eq_conj _).symm,
        ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one]

omit [CompactSpace Y] [T2Space Y] [T2Space X] in
private theorem integral_shift (g : C_c(X, ℂ)) (χ : Y →ₜ* Circle)
    (hg : ∀ q : C(Y, ℂ), (∫ x, g x * q (p x) ∂μ) = ∫ z, star (χ z : ℂ) * q z ∂ν)
    (q : C(Y, ℂ)) :
    (∫ x, g x * (∫ s, h s * q (p x * p s) ∂μ) ∂μ) =
      (∫ s, h s * (χ (p s) : ℂ) ∂μ) * ∫ z, star (χ z : ℂ) * q z ∂ν := by
  let F (x s : X) := g x * h s * q (p x * p s)
  have hc : Continuous (uncurry F) := ((g.continuous.comp continuous_fst).mul
    (h.continuous.comp continuous_snd)).mul (q.continuous.comp
      ((p.continuous.comp continuous_fst).mul (p.continuous.comp continuous_snd)))
  have ht : HasCompactSupport (fun b : X × X => g b.1 * h b.2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (g.hasCompactSupport.prod h.hasCompactSupport) ?_
    exact fun b h' => ⟨subset_tsupport g (left_ne_zero_of_mul h'),
      subset_tsupport h (right_ne_zero_of_mul h')⟩
  calc
    _ = ∫ x, ∫ s, F x s ∂μ ∂μ := by simp only [F, mul_assoc, integral_const_mul]
    _ = ∫ s, ∫ x, F x s ∂μ ∂μ := integral_integral_swap
      (hc.integrable_of_hasCompactSupport ht.mul_right)
    _ = _ := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      let q' : C(Y, ℂ) := ⟨fun z => q (z * p s), q.continuous.comp (continuous_id.mul continuous_const)⟩
      simp only [F, mul_comm (g _) (h _), mul_assoc, integral_const_mul]
      exact congrArg (h s * ·) ((hg q').trans (translate_character ν χ q (p s)))

omit [CompactSpace Y] [T2Space Y] in
/-- A lift of a conjugate character computes the Fourier coefficient of the
translated trace as the trace of the lifted test times the original scalar moment. -/
theorem coefficient (ht : IsTraceClass (R h)) (t : C(Y, ℂ))
    (he : ∀ x, t (p x) = operatorTrace ((A.π x).comp (R h)))
    (g : C_c(X, ℂ)) (htg : IsTraceClass (R g)) (χ : Y →ₜ* Circle)
    (hg : ∀ q : C(Y, ℂ), (∫ x, g x * q (p x) ∂μ) = ∫ z, star (χ z : ℂ) * q z ∂ν) :
    (∫ z, star (χ z : ℂ) * t z ∂ν) =
      (∫ s, h s * (χ (p s) : ℂ) ∂μ) * operatorTrace (R g) := by
  let L := compactlySupportedIntegratedAction μ A.π A.isometry A.continuous g
  have hL : L.comp (R h) = (∫ s, h s * (χ (p s) : ℂ) ∂μ) • R g := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    obtain ⟨q, hq⟩ := A.weight u v
    have h₁ : inner ℂ u (R g v) = ∫ z, star (χ z : ℂ) * q z ∂ν := by
      simpa only [map_one, one_apply_eq_self, one_mul] using (hq g 1).trans
        (by simpa only [map_one, one_mul] using hg q :
          (∫ s, g s * q (p 1 * p s) ∂μ) = ∫ z, star (χ z : ℂ) * q z ∂ν)
    rw [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_right, h₁]
    unfold L
    rw [inner_compactlySupportedIntegratedAction]
    simp_rw [hq]
    exact integral_shift h ν g χ hg q
  rw [← hg t]
  simp_rw [he]
  rw [integral_translatedTrace (R h) A.π A.isometry A.continuous μ g L (fun _ => rfl) ht,
    hL, operatorTrace_smul _ _ htg]

end ScalarTraceFamily
end Langlands.BaseChange.Unitary
