import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.CartanFourierUniqueness
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Detecting shifted Fourier modes by mixed derivatives -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Langlands.RealReductive

open private compact_unique from Langlands.Representation.RealReductive.CartanFourierUniqueness

namespace ShiftedTorusFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (H : ι → E)

/-- The constant coefficient differential operator of a word of directions. -/
def mixed (L : List ι) (F : E → ℂ) : E → ℂ :=
  L.foldr (fun a (g : E → ℂ) X => deriv (fun s : ℝ => g (X + s • H a)) 0) F

private theorem mixed_smooth (L : List ι) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (mixed H L F) := by
  induction L with
  | nil => exact hF
  | cons a L ih =>
    have he : mixed H (a :: L) F = fun X => fderiv ℝ (mixed H L F) X (H a) := by
      funext X
      exact (ih.differentiable (by simp) X).lineDeriv_eq_fderiv
    rw [he]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem mixed_difference (L : List ι) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (Y X : E) :
    mixed H L (fun Z => F (Y + Z) - F Z) X = mixed H L F (Y + X) - mixed H L F X := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih =>
    have hd (Z : E) : DifferentiableAt ℝ (fun s : ℝ => mixed H L F (Z + s • H a)) 0 := by
      apply ((mixed_smooth H L hF).differentiable (by simp) _).comp
      fun_prop
    change deriv (fun s : ℝ => mixed H L _ (X + s • H a)) 0 = _
    simp_rw [ih, ← add_assoc Y]
    exact deriv_sub (hd (Y + X)) (hd X)

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (τ : Measure T) [τ.IsHaarMeasure] [IsProbabilityMeasure τ]

omit [IsTopologicalGroup T] [IsProbabilityMeasure τ] in
private theorem continuous_integrable {g : T → ℂ} (hg : Continuous g) : Integrable g τ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup T] in
private theorem exists_coefficient
    (hsep : ∀ x y : T, x ≠ y → ∃ χ : PontryaginDual T, χ x ≠ χ y)
    {φ : T → ℂ} (hφ : Continuous φ) (hne : φ ≠ 0) :
    ∃ χ : T →* ℂˣ, Continuous χ ∧ (∫ t, φ t * (χ t : ℂ) ∂τ) ≠ 0 := by
  by_contra! h
  apply hne
  have hz : (⟨φ,hφ⟩ : C(T, ℂ)) = 0 := by
    apply compact_unique τ hsep
    intro χ
    let ξ := Circle.toUnits.comp (χ⁻¹ : T →ₜ* Circle).toMonoidHom
    apply h ξ
    refine Units.continuous_iff.mpr ⟨continuous_subtype_val.comp (χ⁻¹ : T →ₜ* Circle).continuous, ?_⟩
    simp only [ξ, MonoidHom.comp_apply, ← map_inv Circle.toUnits]
    exact continuous_subtype_val.comp (χ⁻¹ : T →ₜ* Circle).continuous.inv
  exact congrArg DFunLike.coe hz

omit [IsProbabilityMeasure τ] in
private theorem coefficient_difference {φ : T → ℂ} (hφ : Continuous φ)
    (χ : T →* ℂˣ) (hχ : Continuous χ) (b : T) (z : ℂ) :
    (∫ t, (z * φ (b * t) - φ t) * (χ t : ℂ) ∂τ) =
      (z * (χ b : ℂ)⁻¹ - 1) * (∫ t, φ t * (χ t : ℂ) ∂τ) := by
  have hc := Units.continuous_val.comp hχ
  have hi : Integrable (fun t => φ t * (χ t : ℂ)) τ := continuous_integrable τ (hφ.mul hc)
  have he (t : T) : (z * φ (b * t) - φ t) * (χ t : ℂ) =
      (z * (χ b : ℂ)⁻¹) * (φ (b * t) * (χ (b * t) : ℂ)) - φ t * (χ t : ℂ) := by
    rw [map_mul, Units.val_mul]
    have hb := (χ b).ne_zero
    field_simp
  simp_rw [he]
  rw [integral_sub _ hi, integral_const_mul,
    integral_mul_left_eq_self (fun t => φ t * (χ t : ℂ)), sub_mul, one_mul]
  exact continuous_integrable τ (continuous_const.mul ((hφ.mul hc).comp
    (continuous_const.mul continuous_id)))

/-- A nonzero mixed derivative of a twisted periodic function detects a Fourier mode whose
shifted differential is nonzero on each direction in the word. -/
theorem exists_regular_coefficient
    (hsep : ∀ x y : T, x ≠ y → ∃ χ : PontryaginDual T, χ x ≠ χ y)
    (e : E → T) (he : Continuous e) (h0 : e 0 = 1) (ha : ∀ X Y, e (X + Y) = e X * e Y)
    (r : E →ₗ[ℝ] ℂ) (L : List ι) {φ : T → ℂ} (hφ : Continuous φ)
    {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (ht : ∀ X, F X = Complex.exp (-(r X)) * φ (e X))
    (hne : mixed H L F 0 ≠ 0) :
    ∃ (χ : T →* ℂˣ) (m : E →ₗ[ℝ] ℂ), Continuous χ ∧ (∀ X, (χ (e X) : ℂ) = Complex.exp (m X)) ∧
      (∀ a ∈ L, (m + r) (H a) ≠ 0) ∧ (∫ t, φ t * (χ t : ℂ) ∂τ) ≠ 0 := by
  induction L generalizing F φ with
  | nil =>
    have hφ0 : φ ≠ 0 := by
      intro h
      apply hne
      change F 0 = 0
      rw [ht, h, Pi.zero_apply, mul_zero]
    obtain ⟨χ, hχ, hi⟩ := exists_coefficient τ hsep hφ hφ0
    obtain ⟨m, hm⟩ := RealReductiveGroup.exists_linearMap_exp_of_continuous_map_add
      (f := fun X => (χ (e X) : ℂ)) (Units.continuous_val.comp (hχ.comp he))
      (by simp [h0]) (by intros; simp [ha])
    exact ⟨χ, m, hχ, hm, by simp, hi⟩
  | cons a L ih =>
    obtain ⟨s, hs⟩ : ∃ s : ℝ, mixed H L F (s • H a) ≠ mixed H L F 0 := by
      by_contra! h
      apply hne
      change deriv (fun s : ℝ => mixed H L F (0 + s • H a)) 0 = 0
      simp only [zero_add, h, deriv_const]
    let Y := s • H a
    let ψ (t : T) := Complex.exp (-(r Y)) * φ (e Y * t) - φ t
    let U (X : E) := F (Y + X) - F X
    have hψ : Continuous ψ := by unfold ψ; fun_prop
    have hU : ContDiff ℝ ∞ U := (hF.comp (contDiff_const.add contDiff_id)).sub hF
    have hut (X) : U X = Complex.exp (-(r X)) * ψ (e X) := by
      unfold U ψ
      rw [ht, ht, ha, map_add, neg_add, Complex.exp_add]
      ring
    have hu0 : mixed H L U 0 ≠ 0 := by
      unfold U
      rw [mixed_difference H L hF, add_zero]
      exact sub_ne_zero.mpr hs
    obtain ⟨χ, m, hχ, hm, hL, hi⟩ := ih hψ hU hut hu0
    unfold ψ at hi
    rw [coefficient_difference τ hφ χ hχ, hm, ← Complex.exp_neg, ← Complex.exp_add] at hi
    refine ⟨χ, m, hχ, hm, ?_, right_ne_zero_of_mul hi⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · intro hz
      apply left_ne_zero_of_mul hi
      have hy : -(r Y) + -(m Y) = 0 := by
        rw [← neg_add, add_comm, ← LinearMap.add_apply]
        simp [Y, hz]
      rw [hy, Complex.exp_zero, sub_self]
    · exact hL _ hb

end ShiftedTorusFourier
end Langlands.RealReductive
