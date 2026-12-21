import Langlands.Stabilization.Local.ShiftedCoefficient
import Langlands.Stabilization.Local.ChamberCutoff
import Mathlib.Algebra.BigOperators.Finprod

/-! # Chamber sums on the affine height lattice -/

noncomputable section
open Classical MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Chamber

open GMFamily Spectral
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}

/-- The shift direction is strictly positive on positive coroot rays and
nonnegative on the positive chamber in the height space. -/
def Direction (P : parabolics R a) (w : a →ₗ[ℝ] ℝ) : Prop :=
  DualPositive (restrictedRoot a) P w ∧ ∀ x : a, Positive P x → 0 ≤ w x

/-- A term of the sum in VIII.1.3 (1) after fixing an affine origin. -/
def summand (σ : Measure (RealTorus Λ)) (ω : parabolics R a → a → ℝ)
    (ν : parabolics R a → (a →ₗ[ℝ] ℝ)) (φ : AffineTorus Λ → ℂ)
    (x : Λ) (P : parabolics R a) : ℂ :=
  (ω P x : ℂ) * ∫ t, coefficient φ x (contour (ν P) t) ∂σ

/-- Chamber-weighted Fourier inversion, with the lattice sum outermost. -/
def chamberSum (σ : Measure (RealTorus Λ)) (ω : parabolics R a → a → ℝ)
    (ν : parabolics R a → (a →ₗ[ℝ] ℝ)) (φ : AffineTorus Λ → ℂ) : ℂ :=
  ∑ᶠ x : Λ, ∑ P, summand σ ω ν φ x P

/-- The analytic and chamber-theoretic assertions for the sum, prior to
specialization to the weighted character. -/
def ChamberInversionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} (a : Submodule ℝ E), (∀ r ∈ R, -r ∈ R) →
    (∀ P : parabolics R a, ∃ w, Direction P w) ∧
    ∀ {Λ : AddSubgroup a} (L : List (↥Λ × ℂ)),
      OnCorootRays (fun r : R => restrictedRoot a r) L →
    (∀ (P : parabolics R a) (w : a →ₗ[ℝ] ℝ), Direction P w →
      (∀ᶠ t : ℝ in atTop, DeepShift w (t • w) L)) ∧
    ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (ω : parabolics R a → a → ℝ) (w ν ν' : parabolics R a → (a →ₗ[ℝ] ℝ))
      (φ : AffineTorus Λ → ℂ) (y : Λ), FullLattice Λ → IsPartition ω →
      (∀ P, Direction P (w P)) → (∀ P, DeepShift (w P) (ν P) L) →
      (∀ P, DeepShift (w P) (ν' P) L) → ClearsAt φ y (denominator L) →
      {x : Λ | ∃ P, summand σ ω ν φ x P ≠ 0}.Finite ∧
      summand σ ω ν φ = summand σ ω ν' φ ∧ chamberSum σ ω ν φ = chamberSum σ ω ν' φ

end Langlands.Stabilization.Local.Chamber
