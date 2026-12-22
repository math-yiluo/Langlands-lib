import Langlands.Stabilization.Local.Schwartz.Vanishing

/-! # Compact cuspidal classes with vanishing chamber sums, MW VIII.4.2–4.3 -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Schwartz

open GMFamily Spectral Chamber

universe u t z

/-- A regular function on the complex torus (a finite exponential sum, as for a compactly
supported test) has Fourier coefficients independent of the contour, finitely many of
them nonzero, which reproduce the function. Every chamber sum for a partition of unity
equals the unshifted coefficient. -/
def RegularChamberStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} {Λ : AddSubgroup a}, FullLattice Λ →
  ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (f : Torus Λ → ℂ), f ∈ regular Λ →
    (∀ ν : a →ₗ[ℝ] ℝ, shifted σ ν f = shifted σ 0 f) ∧
    {x : Λ | shifted σ 0 f x ≠ 0}.Finite ∧
    (∀ s, f s = ∑ᶠ x : Λ, shifted σ 0 f x * monomial x s) ∧
    ∀ {R : Finset E} (ω : parabolics R a → a → ℝ), IsPartition ω →
      ∀ ν : parabolics R a → (a →ₗ[ℝ] ℝ), chamberCoefficient σ ω ν f = shifted σ 0 f

/-- The spectral step of MW VIII.4.2 and VIII.4.3. For `ρ` in a family `Rep` of elliptic
representations, `tr ρ` sends a class to the function `λ ↦ I(ρ, λ, ·)` on the complex
torus. Let `φ` be a class whose functions `tr ρ φ` are regular (`φ` compactly supported),
whose chamber sums vanish for every `ρ` at some shift, and for which the separation
property holds: `φ = 0` as soon as `I(ρ, φ) = 0`, the value at `λ = 0`, for every `ρ`
(`φ` cuspidal, MW XI, corollary 4.2(i)). Then `φ = 0`. -/
def CuspidalSeparationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}, FullLattice Λ →
  ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (ω : parabolics R a → a → ℝ), IsPartition ω →
  ∀ {V : Type t} [AddCommGroup V] [Module ℂ V] {Rep : Type z}
    (tr : Rep → V →ₗ[ℂ] (Torus Λ → ℂ)) (φ : V),
    (∀ ρ, tr ρ φ ∈ regular Λ) →
    (∀ ρ, ∃ ν : parabolics R a → (a →ₗ[ℝ] ℝ), chamberCoefficient σ ω ν (tr ρ φ) = 0) →
    ((∀ ρ, tr ρ φ (point Λ 0) = 0) → φ = 0) →
    φ = 0

/-- The Fourier expansion of regular functions with its chamber sums, and the vanishing
of compact cuspidal classes whose elliptic chamber sums vanish. -/
def CuspidalVanishingStatement : Prop :=
  RegularChamberStatement.{u} ∧ CuspidalSeparationStatement.{u, t, z}

end Langlands.Stabilization.Local.Schwartz
