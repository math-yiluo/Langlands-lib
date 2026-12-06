import Mathlib.MeasureTheory.Integral.Prod

/-! # Pairing with an invariant function under probability averaging -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands

/-- In a pairing against an invariant function, averaging the test over a
probability family of measure-preserving transformations leaves the pairing unchanged. -/
def ProbabilityAveragePairingStatement : Prop :=
  ∀ {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]
    (ν : Measure H) [IsProbabilityMeasure ν] (μ : Measure X) [SFinite μ]
    (T : H × X → X) (_ : Measurable T)
    (_ : ∀ᵐ h ∂ν, MeasurePreserving (fun x => T (h, x)) μ μ)
    (b f : X → ℂ) (_ : ∀ᵐ p ∂ν.prod μ, f (T p) = f p.2)
    (_ : Integrable (fun x => conj (b x) * f x) μ),
    (Integrable (fun x => conj (∫ h, b (T (h, x)) ∂ν) * f x) μ) ∧
      ∫ x, conj (∫ h, b (T (h, x)) ∂ν) * f x ∂μ = ∫ x, conj (b x) * f x ∂μ

theorem probabilityAveragePairing : ProbabilityAveragePairingStatement := by
  intro H X _ _ ν _ μ _ T hT h_pres b f h_inv h_pair
  have h_skew : MeasurePreserving (fun p : H × X => (p.1, T p)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun h x => T (h, x))
      hT (h_pres.mono fun _ hh => hh.map_eq)
  have h_pres_T : MeasurePreserving T (ν.prod μ) μ :=
    measurePreserving_snd.comp h_skew
  let pair (x : X) := conj (b x) * f x
  let integrand (p : H × X) := conj (b (T p)) * f p.2
  have h_equal : pair ∘ T =ᵐ[ν.prod μ] integrand :=
    h_inv.mono fun p hp => congrArg (conj (b (T p)) * ·) hp
  have h_integrand : Integrable integrand (ν.prod μ) :=
    (h_pres_T.integrable_comp_of_integrable h_pair).congr h_equal
  have h_inner (x : X) :
      (∫ h, integrand (h, x) ∂ν) = conj (∫ h, b (T (h, x)) ∂ν) * f x := by
    change (∫ h, conj (b (T (h, x))) * f x ∂ν) = _
    rw [integral_mul_const, integral_conj]
  have h_meas : AEStronglyMeasurable pair (Measure.map T (ν.prod μ)) := by
    rw [h_pres_T.map_eq]
    exact h_pair.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · simpa only [h_inner] using h_integrand.integral_prod_right
  · calc
      _ = ∫ p, integrand p ∂ν.prod μ := by
        rw [integral_prod_symm _ h_integrand]
        simp only [h_inner]
      _ = ∫ p, pair (T p) ∂ν.prod μ := integral_congr_ae h_equal.symm
      _ = ∫ x, pair x ∂Measure.map T (ν.prod μ) :=
        (integral_map hT.aemeasurable h_meas).symm
      _ = ∫ x, pair x ∂μ := congrArg (fun m => ∫ x, pair x ∂m) h_pres_T.map_eq

end Langlands
