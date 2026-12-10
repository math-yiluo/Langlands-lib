import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution
import Langlands.Representation.RankinSelberg.FieldTransport.Group
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transport of orbital integrands along unit group isomorphisms

Let `Θ : Aˣ ≃ₜ* A'ˣ` carry the centralizer of `X ∈ A` onto the centralizer of `X' ∈ A'`, and let
tests `f` on `A` and `f'` on `A'` satisfy `f(g⁻¹ X g) = f'(Θ(g)⁻¹ X' Θ(g))` for every unit `g`.
Then the orbital integrands correspond under the induced homeomorphism of coset spaces, so
their integrals and integrability agree for the pushed-forward quotient measure, and compatible
measure triples push forward to compatible triples. -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration

namespace Langlands.HarmonicAnalysis.UnitConjugation

variable {A A' : Type*} [Ring A] [Ring A'] [TopologicalSpace A] [TopologicalSpace A']
  (Θ : Aˣ ≃ₜ* A'ˣ) {X : A} {X' : A'}
  (hH : ∀ g, Θ g ∈ conjugationCentralizer X' ↔ g ∈ conjugationCentralizer X)

/-- The orbital integrands correspond under the coset homeomorphism. -/
theorem orbitalIntegrand_cosetHomeomorph (f : A → ℂ) (f' : A' → ℂ)
    (hf : ∀ g : Aˣ, f (((g⁻¹ : Aˣ) : A) * X * (g : A)) =
      f' ((((Θ g)⁻¹ : A'ˣ) : A') * X' * (Θ g : A'))) (q : LeftQuotient (conjugationCentralizer X)) :
    orbitalIntegrand X' f' (cosetHomeomorph Θ hH q) = orbitalIntegrand X f q := by
  induction q using Quotient.inductionOn with
  | h g => rw [cosetHomeomorph_mk, orbitalIntegrand_mk, orbitalIntegrand_mk, hf]

section Measure

variable [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
  [BorelSpace (LeftQuotient (conjugationCentralizer X))]
  [MeasurableSpace (LeftQuotient (conjugationCentralizer X'))]
  [BorelSpace (LeftQuotient (conjugationCentralizer X'))]

/-- Integrals of corresponding orbital integrands agree for the pushed-forward quotient
measure. -/
theorem integral_orbitalIntegrand_map_cosetHomeomorph (f : A → ℂ) (f' : A' → ℂ)
    (hf : ∀ g : Aˣ, f (((g⁻¹ : Aˣ) : A) * X * (g : A)) =
      f' ((((Θ g)⁻¹ : A'ˣ) : A') * X' * (Θ g : A')))
    (ν : Measure (LeftQuotient (conjugationCentralizer X))) :
    ∫ q, orbitalIntegrand X' f' q ∂(ν.map (cosetHomeomorph Θ hH)) =
      ∫ q, orbitalIntegrand X f q ∂ν := by
  rw [show (ν.map (cosetHomeomorph Θ hH)) =
      ν.map (cosetHomeomorph Θ hH).toMeasurableEquiv from rfl,
    integral_map_equiv]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
    orbitalIntegrand_cosetHomeomorph Θ hH f f' hf q)

/-- Integrability of corresponding orbital integrands agrees for the pushed-forward quotient
measure. -/
theorem integrable_orbitalIntegrand_map_cosetHomeomorph_iff (f : A → ℂ) (f' : A' → ℂ)
    (hf : ∀ g : Aˣ, f (((g⁻¹ : Aˣ) : A) * X * (g : A)) =
      f' ((((Θ g)⁻¹ : A'ˣ) : A') * X' * (Θ g : A')))
    (ν : Measure (LeftQuotient (conjugationCentralizer X))) :
    Integrable (orbitalIntegrand X' f') (ν.map (cosetHomeomorph Θ hH)) ↔
      Integrable (orbitalIntegrand X f) ν := by
  rw [show (ν.map (cosetHomeomorph Θ hH)) =
      ν.map (cosetHomeomorph Θ hH).toMeasurableEquiv from rfl,
    integrable_map_equiv]
  have h : orbitalIntegrand X' f' ∘ (cosetHomeomorph Θ hH).toMeasurableEquiv =
      orbitalIntegrand X f :=
    funext fun q => orbitalIntegrand_cosetHomeomorph Θ hH f f' hf q
  rw [h]

variable [IsTopologicalRing A] [IsTopologicalRing A'] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [MeasurableSpace A'ˣ] [BorelSpace A'ˣ]
  [MeasurableSpace ↥(conjugationCentralizer X)] [BorelSpace ↥(conjugationCentralizer X)]
  [MeasurableSpace ↥(conjugationCentralizer X')] [BorelSpace ↥(conjugationCentralizer X')]

/-- Compatible measure triples for the centralizer of `X` push forward to compatible triples
for the centralizer of `X'`. -/
theorem isCompatible_map_cosetHomeomorph (μ : Measure Aˣ)
    (μC : Measure (conjugationCentralizer X)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer X)))
    (hc : IsCompatible (conjugationCentralizer X) μ μC ν) :
    letI := isMulRightInvariant_map (subgroupEquiv Θ hH) μC
    IsCompatible (conjugationCentralizer X') (μ.map Θ) (μC.map (subgroupEquiv Θ hH))
      (ν.map (cosetHomeomorph Θ hH)) :=
  isCompatible_map_equiv Θ (conjugationCentralizer X) (conjugationCentralizer X')
    (subgroupEquiv Θ hH) (fun _ => rfl) (cosetHomeomorph Θ hH) (fun _ => rfl) μ μC ν hc

end Measure

end Langlands.HarmonicAnalysis.UnitConjugation
