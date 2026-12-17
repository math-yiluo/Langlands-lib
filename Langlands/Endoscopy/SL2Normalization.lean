import Langlands.Endoscopy.SL2Coefficient

/-! # The modified gamma normalization at the tempered parameter -/

noncomputable section

open MeasureTheory Filter Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open scoped Topology

namespace Langlands.Endoscopy.SL2

universe u

/-- The normalized operator after cancellation of the common Euler factor. -/
def normalizedR {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
    (χ : @Quasicharacter F.Carrier _ T.topology)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (s : ℂ) (f : G F.Carrier → ℂ) : G F.Carrier → ℂ :=
  letI := T.topology
  letI := borel F.Carrier
  (epsilon T χ ψ μ.measure s * lFactor T χ (1 + s)) • regularizedJ T χ μ s f

/-- The rank-one input to AGIKMS Theorem 1.8.1 (1), with the meromorphic
normalization, regularity and specialization at the unitary parameter. -/
def NormalizationStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ (χ : Quasicharacter F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ : AdditiveHaarMeasure F.Carrier),
    (∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) → IsSelfDual ψ μ →
    let R := normalizedR T χ ψ μ
    let γA := LocalFactor.arthurGamma (lFactor T χ) (epsilon T χ ψ μ.measure)
    (∀ (s : ℂ), 0 < s.re → ∀ f, IsSection χ s f → R s f = γA s • intertwine μ f) ∧
    (∀ f, IsFamily χ f → ∀ g,
      MeromorphicOn (fun s => R s (f s) g) Set.univ ∧
      AnalyticAt ℂ (fun s => R s (f s) g) 0 ∧
      ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, R s (f s) g = γA s * continuedJ T χ μ s (f s) g) ∧
    (∀ s : ℂ, -1 < s.re → RealizesIntertwiner χ s (R s)) ∧
    (∀ s : ℂ, -1 < s.re → s.re < 1 →
      lFactor T χ (1 + s) ≠ 0 ∧ lFactor T χ⁻¹ (1 - s) ≠ 0 ∧
      ∀ f, IsSection χ s f → stableOmega ψ μ (R s f) =
        lFactor T χ (1 + s) / lFactor T χ⁻¹ (1 - s) * stableOmega ψ μ f) ∧
    (χ⁻¹ = χ → ∀ f, IsSection χ 0 f → stableOmega ψ μ (R 0 f) = stableOmega ψ μ f)

end Langlands.Endoscopy.SL2
