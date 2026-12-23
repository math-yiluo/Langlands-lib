import Langlands.Stabilization.Local.ShiftedPeriods
import Langlands.Stabilization.Local.Schwartz.Vanishing

/-! # Vanishing of the endoscopic chamber sum in MW VIII.3.7 -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Chamber Schwartz GMFamily LatticeDescent

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}

/-- One pole list on the indicated rays suffices for the zero chamber sum at
all heights and on every sufficiently deep system of contours. -/
def Vanishes (σ : Measure (RealTorus Λ)) (ω : parabolics R a → a → ℝ) (F : Torus Λ → ℂ) : Prop :=
  ∃ L : List (↥Λ × ℂ), OnCorootRays (fun r : R => restrictedRoot a r) L ∧ HasPolesIn L F ∧
    ∀ w ν, IsDeep w ν L → chamberCoefficient σ ω ν F = 0

/-- Transfer to the first maps using the restriction of the chamber weights
and the stable vanishing property for each elliptic term. -/
def FirstVanishingStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {Γ : AddSubgroup a}, FullLattice Γ →
  ∀ (τ : Measure (RealTorus Γ)) [τ.IsAddHaarMeasure] [IsProbabilityMeasure τ]
    (ω : parabolics R a → a → ℝ) {I : Type v} [Fintype I]
    (S : I → Finset E) (h : ∀ i, S i ⊆ R) (d : I → ℂ) (F : I → Torus Γ → ℂ),
    (∀ i, ∀ r ∈ S i, -r ∈ S i) → (∀ i, Vanishes τ (restrictWeights (h i) ω) (F i)) →
    Vanishes τ ω (∑ i, d i • F i)

/-- At a fixed elliptic character, `T` gives the ordinary height slices and
`c i` their stable summands in a common height space. -/
def AssemblyVanishingStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}, FullLattice Λ →
  ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (ω : parabolics R a → a → ℝ) {I : Type v} [Fintype I] (Γ : I → AddSubgroup a),
    (∀ i, FullLattice (Γ i)) → (∀ i, Multiples (Γ i) Λ) →
  ∀ (τ : ∀ i, Measure (RealTorus (Γ i))) [∀ i, (τ i).IsAddHaarMeasure]
    [∀ i, IsProbabilityMeasure (τ i)] (T : Λ → ℂ) (c : I → a → ℂ),
    (∀ x, T x = ∑ i, c i x) → (∀ i x, x ∉ Λ → c i x = 0) →
    (∀ i x, x ∉ Γ i → c i x = 0) → (∀ i, RapidlyDecreasing (fun x : Γ i => c i x)) →
    (∀ i, ∃ f, series (fun x : Γ i => c i x) = imaginaryRestriction f ∧ Vanishes (τ i) ω f) →
    ∃ F, series T = imaginaryRestriction F ∧ Vanishes σ ω F

def EndoscopicVanishingStatement : Prop :=
  (ChamberRestrictionStatement.{u} → FirstVanishingStatement.{u,v}) ∧
  (FourierSeriesStatement.{u} → AssemblyVanishingStatement.{u,v})

end Langlands.Stabilization.Local.EndoscopicSpectrum
