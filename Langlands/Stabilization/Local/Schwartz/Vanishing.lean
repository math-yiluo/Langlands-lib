import Langlands.Stabilization.Local.ChamberInversion

/-! # Vanishing of chamber sums of shifted Fourier coefficients -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Schwartz

open GMFamily Spectral Chamber

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}

/-- The chamber sum `∑_P ω_P(x) I(ν_P, x, f)` of the Fourier coefficients of `f` at the
lattice point `x`, each taken on the contour shifted by `ν_P`. -/
def chamberCoefficient (σ : Measure (RealTorus Λ)) (ω : parabolics R a → a → ℝ)
    (ν : parabolics R a → (a →ₗ[ℝ] ℝ)) (f : Torus Λ → ℂ) (x : Λ) : ℂ :=
  ∑ P, (ω P x : ℂ) * shifted σ (ν P) f x

/-- Every chamber `P` carries a direction `w P`, and the shift `ν P` places the whole
integration torus on the side of every pole of `L` selected by `w P`. -/
def IsDeep (w ν : parabolics R a → (a →ₗ[ℝ] ℝ)) (L : List (↥Λ × ℂ)) : Prop :=
  ∀ P, Direction P (w P) ∧ DeepShift (w P) (ν P) L

/-- Away from the zeros of `denominator L`, the product of `f` with this denominator is a
regular function. -/
def HasPolesIn (L : List (↥Λ × ℂ)) (f : Torus Λ → ℂ) : Prop :=
  ∃ g ∈ regular Λ, ∀ t, denominator L t ≠ 0 → f t * denominator L t = g t

/-- If the poles of `f` lie on hyperplanes attached to the roots of a symmetric subset
`S ⊆ R`, the chamber sum over the chambers of `R` equals the chamber sum over the chambers
of `S` with the weights summed over each fibre of `P ↦ P ∩ S`. -/
def ChamberRestrictionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R S : Finset E} (a : Submodule ℝ E) (h : S ⊆ R), (∀ r ∈ S, -r ∈ S) →
    ∀ {Λ : AddSubgroup a}, FullLattice Λ →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (ω : parabolics R a → a → ℝ) (L : List (↥Λ × ℂ)) (f : Torus Λ → ℂ)
      (w ν : parabolics R a → (a →ₗ[ℝ] ℝ)) (w' ν' : parabolics S a → (a →ₗ[ℝ] ℝ)),
    OnCorootRays (fun r : S => restrictedRoot a r) L → HasPolesIn L f →
    IsDeep w ν L → IsDeep w' ν' L →
    chamberCoefficient σ ω ν f = chamberCoefficient σ (restrictWeights h ω) ν' f

/-- The inductive step of the vanishing proposition. The function `Θ` equals `J - C - ∑ F_i`
off the poles. `C` is the finite exponential sum with coefficients the chamber sums of
`J`. Each `F_i` has poles on the roots of a symmetric `S_i ⊆ R`, and its chamber sums for
the restricted weights vanish. Then all chamber sums of `Θ` vanish. -/
def VanishingStepStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} (a : Submodule ℝ E), (∀ r ∈ R, -r ∈ R) →
    ∀ {Λ : AddSubgroup a}, FullLattice Λ →
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (ω : parabolics R a → a → ℝ) (L : List (↥Λ × ℂ))
      {ι : Type v} [Fintype ι] (S : ι → Finset E) (hS : ∀ i, S i ⊆ R)
      (L' : ι → List (↥Λ × ℂ)) (J C Θ : Torus Λ → ℂ) (F : ι → Torus Λ → ℂ)
      (w₀ ν₀ : parabolics R a → (a →ₗ[ℝ] ℝ)),
    IsPartition ω → OnCorootRays (fun r : R => restrictedRoot a r) L → HasPolesIn L J →
    (∀ i, (∀ r ∈ S i, -r ∈ S i) ∧ (∀ p ∈ L' i, p ∈ L) ∧
      OnCorootRays (fun r : S i => restrictedRoot a r) (L' i) ∧ HasPolesIn (L' i) (F i)) →
    IsDeep w₀ ν₀ L →
    {x : Λ | chamberCoefficient σ ω ν₀ J x ≠ 0}.Finite →
    (∀ t, C t = ∑ᶠ x : Λ, chamberCoefficient σ ω ν₀ J x * monomial x t) →
    (∀ t, denominator L t ≠ 0 → Θ t = J t - C t - ∑ i, F i t) →
    (∀ i (w' ν' : parabolics (S i) a → (a →ₗ[ℝ] ℝ)), IsDeep w' ν' (L' i) →
      chamberCoefficient σ (restrictWeights (hS i) ω) ν' (F i) = 0) →
    ∀ w ν : parabolics R a → (a →ₗ[ℝ] ℝ), IsDeep w ν L → chamberCoefficient σ ω ν Θ = 0

/-- The restriction of chamber sums and the inductive step of the vanishing proposition. -/
def VanishingStatement : Prop :=
  ChamberRestrictionStatement.{u} ∧ VanishingStepStatement.{u, v}

end Langlands.Stabilization.Local.Schwartz
