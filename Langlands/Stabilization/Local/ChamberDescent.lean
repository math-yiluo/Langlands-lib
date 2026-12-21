import Langlands.Stabilization.Local.ChamberInversion

/-! # Passage of finite descent identities through chamber inversion -/

noncomputable section
open Classical MeasureTheory Filter

namespace Langlands.Stabilization.Local.Chamber
open GMFamily Spectral

universe u v

/-- The value along a ray of shifts. On rational functions with coroot
poles under the hypotheses below the limit is eventually attained. -/
def chamberLimit {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
    (σ : Measure (RealTorus Λ)) (ω : parabolics R a → a → ℝ)
    (w : parabolics R a → (a →ₗ[ℝ] ℝ)) (φ : AffineTorus Λ → ℂ) : ℂ :=
  limUnder atTop fun t : ℝ => chamberSum σ ω (fun P => t • w P) φ

/-- The analytic implication used for VIII.1.3(2) and VIII.1.4(3).
The identity before inversion is required only away from the given poles. -/
def ChamberDescentStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (ω : parabolics R a → a → ℝ) (w : parabolics R a → (a →ₗ[ℝ] ℝ)),
    (∀ r ∈ R, -r ∈ R) → FullLattice Λ → IsPartition ω → (∀ P, Direction P (w P)) →
    (∀ (φ : AffineTorus Λ → ℂ) (y : Λ) (L : List (↥Λ × ℂ)),
      OnCorootRays (fun r : R => restrictedRoot a r) L → ClearsAt φ y (denominator L) →
      (∀ᶠ t : ℝ in atTop, chamberSum σ ω (fun P => t • w P) φ = chamberLimit σ ω w φ) ∧
      ∀ ν : parabolics R a → (a →ₗ[ℝ] ℝ), (∀ P, DeepShift (w P) (ν P) L) →
        chamberLimit σ ω w φ = chamberSum σ ω ν φ) ∧
    ∀ {ι : Type v} [Fintype ι] (S : ι → Finset E) (sub : ∀ i, S i ⊆ R)
      (v : ∀ i, parabolics (S i) a → (a →ₗ[ℝ] ℝ))
      (φ : AffineTorus Λ → ℂ) (ψ : ι → AffineTorus Λ → ℂ) (d : ι → ℂ)
      (y : ι → Λ) (L : ι → List (↥Λ × ℂ)),
      (∀ i, ∀ r ∈ S i, -r ∈ S i) → (∀ i P, Direction P (v i P)) →
      (∀ i, OnCorootRays (fun r : S i => restrictedRoot a r) (L i)) →
      (∀ i, ClearsAt (ψ i) (y i) (denominator (L i))) →
      (∀ z : Torus Λ, (∀ i, denominator (L i) z ≠ 0) →
        φ (z, 1) = ∑ i, d i * ψ i (z, 1)) →
      chamberLimit σ ω w φ = ∑ i, d i * chamberLimit σ (restrictWeights (sub i) ω) (v i) (ψ i)

end Langlands.Stabilization.Local.Chamber
