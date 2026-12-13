import Langlands.TraceFormula.TwistedOrbitalProduct

/-! # Partial orbital integration of a finite expansion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open MeasureTheory Topology Langlands.QuotientIntegration Langlands.TraceFormula

variable {H J G : Type*} [Group H] [Group J] [Group G]
  [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace G]
  (D : H × J ≃ₜ* G) (σ : H →* H) (τ : J →* J) (θ : G →* G)
  (hθ : ∀ p, θ (D p) = D (σ p.1, τ p.2)) (δ : G)
  [MeasurableSpace (LeftQuotient (twistedCentralizer σ (D.symm δ).1))]
  (ν : Measure (LeftQuotient (twistedCentralizer σ (D.symm δ).1)))

/-- Integrate a test in the first factor along the twisted orbit of the
first component of the reference element, leaving a test on the last group. -/
def orbitalSlice (f : G → ℂ) (y : J) : ℂ :=
  twistedOrbitalIntegral σ (D.symm δ).1 ν (fun x => f (D (x, y)))

section Product
variable [IsTopologicalGroup H] [IsTopologicalGroup J]
variable [BorelSpace (LeftQuotient (twistedCentralizer σ (D.symm δ).1))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer τ (D.symm δ).2))]
  [BorelSpace (LeftQuotient (twistedCentralizer τ (D.symm δ).2))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
  [SecondCountableTopology (LeftQuotient (twistedCentralizer σ (D.symm δ).1))]
  (η : Measure (LeftQuotient (twistedCentralizer τ (D.symm δ).2)))
  [SFinite ν] [SFinite η]

/-- Fubini for the product quotient with an arbitrary integrable orbit function. -/
theorem twistedOrbitalIntegral_eq_slice (f : G → ℂ)
    (hf : Integrable (twistedOrbitFunction θ δ f)
      (twistedOrbitProductMeasure D σ τ θ hθ δ ν η)) :
    twistedOrbitalIntegral θ δ (twistedOrbitProductMeasure D σ τ θ hθ δ ν η) f =
      twistedOrbitalIntegral τ (D.symm δ).2 η (orbitalSlice D σ δ ν f) := by
  let e := twistedOrbitProductHomeomorph D σ τ θ hθ δ
  have hi := (integrable_map_equiv e.toMeasurableEquiv (twistedOrbitFunction θ δ f)
    (μ := ν.prod η)).mp hf
  refine (integral_map_equiv e.toMeasurableEquiv (twistedOrbitFunction θ δ f)).trans ?_
  refine (integral_prod_symm _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards with r
  induction r using Quotient.inductionOn with
  | h y =>
    rw [twistedOrbitFunction_mk]
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | h x =>
      change twistedOrbitFunction θ δ f
        (twistedOrbitProductHomeomorph D σ τ θ hθ δ (Quotient.mk _ x, Quotient.mk _ y)) = _
      rw [twistedOrbitProductHomeomorph_mk D σ τ θ hθ δ (x, y)]
      change f (twistedConj θ (D (x, y)) δ) = f (D (twistedConj σ x (D.symm δ).1,
        twistedConj τ y (D.symm δ).2))
      change f ((D (x, y))⁻¹ * δ * θ (D (x, y))) =
        f (D ((x, y)⁻¹ * D.symm δ * (σ x, τ y)))
      rw [map_mul, map_mul, map_inv, D.apply_symm_apply, hθ]

end Product

/-- To evaluate the slice of a finite sum of products only the first-factor
orbit functions need be integrable term by term. -/
theorem orbitalSlice_sum {I : Type*} [Fintype I] (c : I → ℂ) (a : I → H → ℂ)
    (b : I → J → ℂ) (f : G → ℂ) (he : ∀ x y, f (D (x, y)) = ∑ i, c i * (a i x * b i y))
    (ha : ∀ i, Integrable (twistedOrbitFunction σ (D.symm δ).1 (a i)) ν) :
    orbitalSlice D σ δ ν f = (fun t => ∑ i, (c i * twistedOrbitalIntegral σ (D.symm δ).1 ν (a i)) * b i t) := by
  funext t
  have h (q : LeftQuotient (twistedCentralizer σ (D.symm δ).1)) :
      twistedOrbitFunction σ (D.symm δ).1 (fun x => f (D (x, t))) q =
      ∑ i, (c i * twistedOrbitFunction σ (D.symm δ).1 (a i) q) * b i t := by
    induction q using Quotient.inductionOn with
    | h x => simp only [twistedOrbitFunction_mk, he, mul_assoc]
  unfold orbitalSlice twistedOrbitalIntegral
  rw [funext h, integral_finsetSum _ (fun i _ => ((ha i).const_mul (c i)).mul_const (b i t))]
  simp only [integral_mul_const, integral_const_mul]

end Langlands.BaseChange.Unitary
