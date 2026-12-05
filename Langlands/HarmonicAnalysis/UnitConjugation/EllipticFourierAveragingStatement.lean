import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientConjugation
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticElement
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet

/-! # Central quotient averaging of Fourier-transformed elliptic tests -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open Function MeasureTheory Set UnitConjugation

universe u v

/-- The conjugation average of a Fourier-transformed test supported in a regular
elliptic Cartan saturation is represented by a locally integrable density. -/
def EllipticFourierAveragingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    let Q := Aˣ ⧸ Subgroup.center Aˣ
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (X : A), X ∈ regularSet F A → IsEllipticElement X →
      ∀ (g : SchwartzBruhat A),
        support (g : A → ℂ) ⊆ conjugationSaturation
          {Y | Y ∈ regularSet F A ∧ Y * X = X * Y ∧ IsEllipticElement Y} →
        let gHat := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
        let kernel (f : SchwartzBruhat A) (q : Q) :=
          ∫ Y, f Y * gHat (centralQuotientConjugation F q Y) ∂μ.measure
        (∀ f : SchwartzBruhat A, Integrable (kernel f) ν) ∧
        ∃ θ : A → ℂ, LocallyIntegrable θ μ.measure ∧ ∀ f : SchwartzBruhat A,
          (∫ q, kernel f q ∂ν) = ∫ Y, θ Y * f Y ∂μ.measure

/-- The elliptic Fourier average admits a locally integrable density with a
continuous weight of norm at most one fixed by small right shifts. -/
def EllipticFourierWeightedAveragingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    let Q := Aˣ ⧸ Subgroup.center Aˣ
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (w : Q → ℂ), Continuous w → (∀ q, ‖w q‖ ≤ 1) →
      ∀ V : Set Aˣ, IsOpen V → (1 : Aˣ) ∈ V →
      (∀ (q : Q) (t : Aˣ), t ∈ V → w (q * (t : Q)) = w q) →
      ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (X : A), X ∈ regularSet F A → IsEllipticElement X →
      ∀ (g : SchwartzBruhat A),
        support (g : A → ℂ) ⊆ conjugationSaturation
          {Y | Y ∈ regularSet F A ∧ Y * X = X * Y ∧ IsEllipticElement Y} →
        let gHat := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
        let kernel (f : SchwartzBruhat A) (q : Q) :=
          ∫ Y, f Y * (w q * gHat (centralQuotientConjugation F q Y)) ∂μ.measure
        (∀ f : SchwartzBruhat A, Integrable (kernel f) ν) ∧
        ∃ θ : A → ℂ, LocallyIntegrable θ μ.measure ∧ ∀ f : SchwartzBruhat A,
          (∫ q, kernel f q ∂ν) = ∫ Y, θ Y * f Y ∂μ.measure

end Langlands.HarmonicAnalysis
