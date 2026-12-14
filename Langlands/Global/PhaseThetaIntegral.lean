import Langlands.Global.QuadraticPhaseSeries

/-! # Fourier invariance for an averaged lattice sum -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Global.WeilSiegel

variable {X Y I : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (b : X → X → Circle) (Γ : AddSubgroup X)
    (ν : Measure Y) (A : Y → X ≃ᵐ X)

/-- Average the lattice sum over a measured family of transformations. -/
def thetaIntegral (f : X → ℂ) : ℂ :=
  ∫ y, ∑' γ : Γ, f (A y γ) ∂ν

omit [AddCommGroup X] in
/-- A measure-preserving isometry of the pairing commutes with the transform. -/
theorem phaseFourier_comp_isometry (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hb : ∀ x y, b (T x) (T y) = b x y) (f : X → ℂ) (z : X) :
    phaseFourier μ b (f ∘ T) z = phaseFourier μ b f (T z) := by
  unfold phaseFourier
  rw [← hT.integral_comp' (fun x => f x * (b x (T z) : ℂ))]
  simp only [Function.comp_apply, hb]

theorem thetaIntegral_fourier (f : X → ℂ)
    (hA : ∀ᵐ y ∂ν, MeasurePreserving (A y) μ μ ∧ ∀ x z, b (A y x) (A y z) = b x z)
    (hp : ∀ᵐ y ∂ν, (∑' γ : Γ, phaseFourier μ b (f ∘ A y) γ) = ∑' γ : Γ, f (A y γ)) :
    thetaIntegral Γ ν A (phaseFourier μ b f) = thetaIntegral Γ ν A f := by
  apply integral_congr_ae
  filter_upwards [hA, hp] with y hy hpy
  exact (tsum_congr fun γ : Γ =>
    (phaseFourier_comp_isometry μ b (A y) hy.1 hy.2 f γ).symm).trans hpy

/-- Remove the term from the origin. -/
def puncturedThetaIntegral (f : X → ℂ) : ℂ :=
  ∫ y, ∑' γ : {γ : Γ // γ ≠ 0}, f (A y γ.val) ∂ν

theorem thetaIntegral_eq_add_punctured [IsFiniteMeasure ν] (f : X → ℂ)
    (h0 : ∀ᵐ y ∂ν, A y 0 = 0)
    (hs : ∀ᵐ y ∂ν, Summable fun γ : Γ => f (A y γ))
    (hi : Integrable (fun y => ∑' γ : Γ, f (A y γ)) ν) :
    thetaIntegral Γ ν A f = ν.real Set.univ • f 0 + puncturedThetaIntegral Γ ν A f := by
  have he : (fun y => (∑' γ : Γ, f (A y γ)) - f 0) =ᵐ[ν]
      fun y => ∑' γ : {γ : Γ // γ ≠ 0}, f (A y γ.val) := by
    filter_upwards [h0, hs] with y hy hsy
    have h := hsy.tsum_subtype_add_tsum_subtype_compl {(0 : Γ)}
    rw [tsum_eq_single (⟨0, rfl⟩ : ({0} : Set Γ)) (fun x hx => (hx (Subsingleton.elim _ _)).elim)] at h
    change f (A y 0) + _ = _ at h
    rw [hy] at h
    exact sub_eq_iff_eq_add'.mpr h.symm
  have h := integral_congr_ae he
  rw [integral_sub hi (integrable_const _), integral_const] at h
  exact (sub_eq_iff_eq_add'.mp h)

/-- The nonzero part of the quadratic phase expression, after removing
only the point evaluation. The integral at zero frequency remains. -/
def phaseIntegralSeries (q : I → X → Circle) (f : X → ℂ) : ℂ :=
  (∫ x, f x ∂μ) + ∑' i, ∫ x, f x * (((q i x)⁻¹ : Circle) : ℂ) ∂μ

theorem puncturedTheta_sub_phaseIntegralSeries_fourier [IsFiniteMeasure ν]
    (q : I → X → Circle) (f : X → ℂ)
    (hA : ∀ᵐ y ∂ν, MeasurePreserving (A y) μ μ ∧ ∀ x z, b (A y x) (A y z) = b x z)
    (h0 : ∀ᵐ y ∂ν, A y 0 = 0)
    (hp : ∀ᵐ y ∂ν, HasSum (fun γ : Γ => phaseFourier μ b (f ∘ A y) γ) (∑' γ : Γ, f (A y γ)))
    (hs : ∀ᵐ y ∂ν, Summable fun γ : Γ => f (A y γ))
    (hi : Integrable (fun y => ∑' γ : Γ, f (A y γ)) ν)
    (hQ : quadraticPhaseSeries μ q (phaseFourier μ b f) = quadraticPhaseSeries μ q f) :
    puncturedThetaIntegral Γ ν A (phaseFourier μ b f) -
      ν.real Set.univ • phaseIntegralSeries μ q (phaseFourier μ b f) =
    puncturedThetaIntegral Γ ν A f - ν.real Set.univ • phaseIntegralSeries μ q f := by
  have he : ∀ᵐ y ∂ν, HasSum (fun γ : Γ => phaseFourier μ b f (A y γ)) (∑' γ : Γ, f (A y γ)) := by
    filter_upwards [hA, hp] with y hy hpy
    simp_rw [phaseFourier_comp_isometry μ b (A y) hy.1 hy.2] at hpy
    exact hpy
  have hF := hi.congr (he.mono fun _ h => h.tsum_eq.symm)
  have h := thetaIntegral_fourier μ b Γ ν A f hA (hp.mono fun _ h => h.tsum_eq)
  rw [thetaIntegral_eq_add_punctured Γ ν A _ h0 (he.mono fun _ h => h.summable) hF,
    thetaIntegral_eq_add_punctured Γ ν A _ h0 hs hi] at h
  simp only [quadraticPhaseSeries, add_assoc] at hQ
  change phaseFourier μ b f 0 + phaseIntegralSeries μ q (phaseFourier μ b f) =
    f 0 + phaseIntegralSeries μ q f at hQ
  have hc := congrArg (fun z : ℂ => ν.real Set.univ • z) hQ
  simp only [smul_add] at hc
  simpa only [add_sub_add_left_eq_sub] using congrArg₂ (fun x y : ℂ => x - y) h hc

end Langlands.Global.WeilSiegel
