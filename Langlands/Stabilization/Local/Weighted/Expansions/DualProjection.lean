import Langlands.Stabilization.Local.Weighted.Expansions.DualHaar
import Langlands.Representation.Hecke.TestFunction

/-! # Fourier projection of a linear distribution to a compact open coset -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory HarmonicAnalysis

universe u v

/-- A common level of left invariance for the test and distribution, projected
onto the abelian quotient, suffices to invert the twisted evaluations. -/
def DualProjectionStatement : Prop :=
  ∀ {D : Type u} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
    (μ : Measure D) [μ.IsHaarMeasure] (ν : Measure (PontryaginDual D)) [ν.IsHaarMeasure],
    IsDualHaar μ ν →
    ∀ {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      (q : H →* D), Continuous q →
    ∀ (δ : SchwartzBruhat H →ₗ[ℂ] ℂ) (f : SchwartzBruhat H)
      (K : OpenSubgroup D), IsCompact (K : Set D) →
    (∀ x ∈ K, ∃ z : H, q z = x ∧ Hecke.TestFunction.leftTranslate z f = f ∧
      ∀ φ, δ (Hecke.TestFunction.leftTranslate z φ) = δ φ) →
    ∃ W : PontryaginDual D → SchwartzBruhat H,
      (∀ κ h, W κ h = (κ (q h) : ℂ) * f h) ∧
      ∀ d : D, ∃ P : SchwartzBruhat H,
        (∀ h, P h = (K : Set D).indicator (fun _ => f h) (q h * d⁻¹)) ∧
        Integrable (fun κ : PontryaginDual D => δ (W κ) * (κ d : ℂ)⁻¹) ν ∧
        (∫ κ : PontryaginDual D, δ (W κ) * (κ d : ℂ)⁻¹ ∂ν) =
          (μ.real (K : Set D) : ℂ)⁻¹ * δ P

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.DualProjectionStatement
