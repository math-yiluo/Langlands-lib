import Langlands.Stabilization.Local.ChamberInversion

/-! # Imaginary twists of the chamber sum -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local

universe u

namespace Spectral

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- Add an imaginary parameter in exponential coordinates. -/
def translate (μ : RealTorus Λ) (z : Torus Λ) : Torus Λ :=
  point Λ (z.property.choose + Complex.I • Complex.ofRealAm.toLinearMap.comp μ.out)

/-- Twist a function using the splitting at the affine origin. -/
def twist (μ : RealTorus Λ) (φ : AffineTorus Λ → ℂ) (p : AffineTorus Λ) : ℂ :=
  φ (translate μ p.1, p.2)

end Spectral

namespace Chamber

open GMFamily Spectral

/-- The translation formula in the proof of VIII.1.3(ii), including uniform
finite support, and the eigenvalue identity used for VIII.1.4(5). -/
def ChamberTranslationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (ω : parabolics R a → a → ℝ) (ν : parabolics R a → (a →ₗ[ℝ] ℝ))
    (φ : AffineTorus Λ → ℂ),
    (∀ (μ : RealTorus Λ) (x : Λ) (P : parabolics R a),
      summand σ ω ν (twist μ φ) x P = phase x μ * summand σ ω ν φ x P) ∧
    (∀ (μ : RealTorus Λ) (c : ℂ), (∀ p, twist μ φ p = c * φ p) →
      chamberSum σ ω ν (twist μ φ) = c * chamberSum σ ω ν φ) ∧
    ∀ (L : List (↥Λ × ℂ)) (w : parabolics R a → (a →ₗ[ℝ] ℝ)) (y : Λ),
      (∀ r ∈ R, -r ∈ R) → OnCorootRays (fun r : R => restrictedRoot a r) L →
      FullLattice Λ → IsPartition ω → (∀ P, Direction P (w P)) →
      (∀ P, DeepShift (w P) (ν P) L) → ClearsAt φ y (denominator L) →
      ∃ S : Finset Λ, ∀ μ : RealTorus Λ,
        (∀ x ∉ S, ∀ P, summand σ ω ν (twist μ φ) x P = 0) ∧
        chamberSum σ ω ν (twist μ φ) =
          ∑ x ∈ S, phase x μ * ∑ P, summand σ ω ν φ x P

end Chamber
end Langlands.Stabilization.Local
