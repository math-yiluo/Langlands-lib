import Langlands.Stabilization.Local.ShiftedCoefficient
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Descent of coroot denominators along commensurable height lattices -/

noncomputable section
open Classical Complex

namespace Langlands.Stabilization.Local.LatticeDescent
open Spectral

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ Γ : AddSubgroup V}

/-- Every exponent of the source has a positive multiple in the target lattice. -/
def Multiples (Γ Λ : AddSubgroup V) : Prop := ∀ x : Γ, ∃ n : ℕ, 0 < n ∧ n • x.val ∈ Λ

/-- The shift of the complex parameter by an imaginary period. -/
def imag (μ : V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] ℂ := I • ofRealAm.toLinearMap.comp μ

/-- A normalized linear combination of a translate by a target period and the
identity. The parameter `c` is a nontrivial eigenvalue of translation. -/
structure Step (Λ : AddSubgroup V) where
  μ : V →ₗ[ℝ] ℝ
  mem : μ ∈ periods Λ
  c : ℂ
  ne : c ≠ 1

/-- Successive normalized combinations, starting at the right end of the list. -/
def project : List (Step Λ) → ((V →ₗ[ℝ] ℂ) → ℂ) → (V →ₗ[ℝ] ℂ) → ℂ
  | [], f => f
  | q :: qs, f => fun l => (project qs f (l + imag q.μ) - q.c * project qs f l) / (1 - q.c)

/-- Lift to the common parameter space. -/
def lift (f : Torus Γ → ℂ) (l : V →ₗ[ℝ] ℂ) : ℂ := f (point Γ l)

/-- Enlarge the denominator to powers with exponents in the target, then
eliminate the nonperiodic monomials of the resulting numerator. -/
def LatticeDescentStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ Γ : AddSubgroup V},
    FullLattice Λ → Multiples Γ Λ →
    ∀ {κ : Type u} (coroot : κ → V) (L : List (↥Γ × ℂ)) (f : Torus Γ → ℂ),
    OnCorootRays coroot L → (∃ g ∈ regular Γ, ∀ t, denominator L t ≠ 0 →
      f t * denominator L t = g t) →
    ∃ K : List (↥Λ × ℂ), OnCorootRays coroot K ∧
      (∀ w ν, DeepShift w ν K → DeepShift w ν L) ∧
      (∀ l, lift (denominator K) l ≠ 0 → lift (denominator L) l ≠ 0) ∧
      ∃ (qs : List (Step Λ)) (g : Torus Λ → ℂ), g ∈ regular Λ ∧
        ∀ l, lift (denominator K) l ≠ 0 → project qs (lift f) l * lift (denominator K) l = lift g l

end Langlands.Stabilization.Local.LatticeDescent
