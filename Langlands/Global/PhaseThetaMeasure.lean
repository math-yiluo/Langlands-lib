import Langlands.Global.PhaseThetaIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The measure of a family of punctured lattices -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Global.WeilSiegel

variable {X Y I : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableSpace Y]
    (Γ : AddSubgroup X) (ν : Measure Y) (A : Y → X ≃ᵐ X)

local notation "P" => {γ : Γ // γ ≠ 0}

/-- Average the counting measures on the images of the nonzero lattice points. -/
def puncturedThetaMeasure : Measure X :=
  (ν.prod (Measure.count : Measure P)).map (fun p => A p.1 p.2.val)

variable [Countable Γ] [MeasurableSingletonClass X] [IsFiniteMeasure ν]
    (hA : ∀ γ : Γ, Measurable fun y => A y γ)

include hA in
theorem puncturedThetaMeasure_apply (s : Set X) (hs : MeasurableSet s) :
    puncturedThetaMeasure Γ ν A s = ∑' γ : P, ν {y | A y γ.val ∈ s} := by
  have hm : Measurable (fun p : Y × P => A p.1 p.2.val) :=
    measurable_from_prod_countable_left fun γ => hA γ.val
  rw [puncturedThetaMeasure, Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), lintegral_count]
  rfl

include hA in
theorem integral_puncturedThetaMeasure (f : X → ℂ) (hf : Integrable f (puncturedThetaMeasure Γ ν A)) :
    (∫ x, f x ∂puncturedThetaMeasure Γ ν A) = puncturedThetaIntegral Γ ν A f ∧
    (∀ᵐ y ∂ν, Summable fun γ : Γ => f (A y γ)) ∧
    Integrable (fun y => ∑' γ : P, f (A y γ.val)) ν := by
  let g := fun p : Y × P => A p.1 p.2.val
  have hm : Measurable g := measurable_from_prod_countable_left fun γ => hA γ.val
  have hi : Integrable (f ∘ g) (ν.prod Measure.count) := hf.comp_aemeasurable hm.aemeasurable
  have he : (fun y => ∫ γ : P, (f ∘ g) (y, γ) ∂Measure.count) =ᵐ[ν]
      fun y => ∑' γ : P, f (A y γ.val) := by
    filter_upwards [hi.prod_right_ae] with y hy
    rw [integral_countable hy]
    simp [measureReal_def, g]
  refine ⟨?_, ?_, hi.integral_prod_left.congr he⟩
  · rw [puncturedThetaMeasure, integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact (integral_prod _ hi).trans (integral_congr_ae he)
  · filter_upwards [hi.prod_right_ae] with y hy
    exact ((Set.finite_singleton (0 : Γ)).summable_compl_iff).mp
      (integrable_count_iff.mp hy).of_norm

include hA in
theorem integrable_theta_of_punctured (h0 : ∀ᵐ y ∂ν, A y 0 = 0)
    (f : X → ℂ) (hf : Integrable f (puncturedThetaMeasure Γ ν A)) :
    Integrable (fun y => ∑' γ : Γ, f (A y γ)) ν := by
  obtain ⟨-, hs, hi⟩ := integral_puncturedThetaMeasure Γ ν A hA f hf
  apply ((integrable_const (f 0)).add hi).congr
  filter_upwards [h0, hs] with y hy hsy
  have h := hsy.tsum_subtype_add_tsum_subtype_compl {(0 : Γ)}
  rw [tsum_eq_single (⟨0, rfl⟩ : ({0} : Set Γ)) (fun x hx => (hx (Subsingleton.elim _ _)).elim)] at h
  change f (A y 0) + _ = _ at h
  rw [hy] at h
  exact h

include hA in
/-- A measure version of cancellation at the origin. Integrability against
the punctured measure supplies the summability needed in the theta integral. -/
theorem integral_puncturedThetaMeasure_sub_series_fourier (μ : Measure X) (b : X → X → Circle)
    (q : I → X → Circle) (f : X → ℂ)
    (hiso : ∀ᵐ y ∂ν, MeasurePreserving (A y) μ μ ∧ ∀ x z, b (A y x) (A y z) = b x z)
    (h0 : ∀ᵐ y ∂ν, A y 0 = 0)
    (hp : ∀ᵐ y ∂ν, HasSum (fun γ : Γ => phaseFourier μ b (f ∘ A y) γ) (∑' γ : Γ, f (A y γ)))
    (hf : Integrable f (puncturedThetaMeasure Γ ν A))
    (hF : Integrable (phaseFourier μ b f) (puncturedThetaMeasure Γ ν A))
    (hQ : quadraticPhaseSeries μ q (phaseFourier μ b f) = quadraticPhaseSeries μ q f) :
    (∫ x, phaseFourier μ b f x ∂puncturedThetaMeasure Γ ν A) -
      ν.real Set.univ • phaseIntegralSeries μ q (phaseFourier μ b f) =
    (∫ x, f x ∂puncturedThetaMeasure Γ ν A) - ν.real Set.univ • phaseIntegralSeries μ q f := by
  obtain ⟨he, hs, -⟩ := integral_puncturedThetaMeasure Γ ν A hA f hf
  rw [he, (integral_puncturedThetaMeasure Γ ν A hA _ hF).1]
  exact puncturedTheta_sub_phaseIntegralSeries_fourier μ b Γ ν A q f hiso h0 hp hs
    (integrable_theta_of_punctured Γ ν A hA h0 f hf) hQ

end Langlands.Global.WeilSiegel
