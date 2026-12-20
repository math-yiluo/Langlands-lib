import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Affine parameters and rational functions with coroot poles -/

noncomputable section
open Classical Complex
open scoped Real

namespace Langlands.Stabilization.Local.Spectral

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V)

/-- Real periods of the height lattice in the dual space. -/
def periods : AddSubgroup (V →ₗ[ℝ] ℝ) where
  carrier := {μ | ∀ x : Λ, ∃ n : ℤ, μ x = n * (2 * π)}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro μ ν hμ hν x
    obtain ⟨m, hm⟩ := hμ x
    obtain ⟨n, hn⟩ := hν x
    exact ⟨m+n, by rw [LinearMap.add_apply, hm, hn, Int.cast_add, add_mul]⟩
  neg_mem' := by
    intro μ hμ x
    obtain ⟨m, hm⟩ := hμ x
    exact ⟨-m, by rw [LinearMap.neg_apply, hm, Int.cast_neg, neg_mul]⟩

/-- Real affine periods in coordinates based at a lattice point. -/
def AffinePeriod (μ : V →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ x : Λ, ∃ n : ℤ, μ x + c = n * (2 * π)

/-- The imaginary integration variable, with the factor `i` suppressed. -/
abbrev RealTorus := (V →ₗ[ℝ] ℝ) ⧸ periods Λ

/-- The complex parameter quotient in exponential coordinates. -/
def Torus := ↥(Set.range fun l : V →ₗ[ℝ] ℂ => fun x : Λ => exp (l x))

/-- The quotient map. -/
def point (l : V →ₗ[ℝ] ℂ) : Torus Λ := ⟨_, l, rfl⟩

/-- Coordinate in the affine quotient for the constant part of a form. -/
def scalar (c : ℂ) : ℂˣ := Units.mk0 (exp c) (exp_ne_zero c)

/-- The affine parameter quotient, split at the coordinate origin. -/
abbrev AffineTorus := Torus Λ × ℂˣ

/-- Polynomial functions in exponential lattice coordinates. -/
def regular : Subalgebra ℂ (Torus Λ → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun x : Λ => fun t : Torus Λ => t.val x)

variable {Λ}

/-- Lattice monomial. Negative lattice vectors give inverse monomials. -/
def monomial (x : Λ) (t : Torus Λ) : ℂ := t.val x

/-- The unique lift with value zero at `x`, in exponential coordinates. -/
def sectionAt (x : Λ) (t : Torus Λ) : AffineTorus Λ :=
  (t, scalar (-t.property.choose x))

/-- Remove the value of the affine exponential at `x`. -/
def stripped (φ : AffineTorus Λ → ℂ) (x : Λ) (p : AffineTorus Λ) : ℂ :=
  φ p / ((p.2 : ℂ) * monomial x p.1)

/-- The projected function using the section at the coordinate origin. -/
def coefficient (φ : AffineTorus Λ → ℂ) (x : Λ) (t : Torus Λ) : ℂ :=
  stripped φ x (t, 1)

/-- Condition (2) on an arbitrary domain, including the imaginary locus. -/
def DescendsOn (D : Set (AffineTorus Λ)) (φ : AffineTorus Λ → ℂ) (x : Λ) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → stripped φ x p = stripped φ x q

/-- Polynomiality of the stripped function. -/
def IsPolynomialAt (φ : AffineTorus Λ → ℂ) (x : Λ) : Prop :=
  DescendsOn Set.univ φ x ∧ coefficient φ x ∈ regular Λ

/-- A regular nonzero denominator and a numerator that agree with the function
where the denominator does not vanish. No value is prescribed at poles. -/
def ClearsAt (φ : AffineTorus Λ → ℂ) (x : Λ) (d : Torus Λ → ℂ) : Prop :=
  DescendsOn Set.univ φ x ∧ d ∈ regular Λ ∧ d ≠ 0 ∧
    ∃ f ∈ regular Λ, ∀ t, d t ≠ 0 → coefficient φ x t * d t = f t

/-- Condition (4). -/
def IsRationalAt (φ : AffineTorus Λ → ℂ) (x : Λ) : Prop := ∃ d, ClearsAt φ x d

/-- Denominator with possible repeated factors `exp(l(α̌)) - c`. -/
def denominator (L : List (↥Λ × ℂ)) (t : Torus Λ) : ℂ :=
  (L.map fun p => monomial p.1 t - p.2).prod

/-- Each exponent is a nonzero lattice representative on one of the given rays. -/
def OnCorootRays {ι : Type v} (coroot : ι → V) (L : List (↥Λ × ℂ)) : Prop :=
  ∀ p ∈ L, p.1 ≠ 0 ∧ ∃ i : ι, ∃ s : ℝ, 0 < s ∧ p.1.val = s • coroot i

/-- Condition (5), allowing the choice of integral coroot normalization. -/
def HasCorootPolesAt {ι : Type v} (coroot : ι → V) (φ : AffineTorus Λ → ℂ) (x : Λ) : Prop :=
  ∃ L, OnCorootRays coroot L ∧ ClearsAt φ x (denominator L)

/-- The coordinate relations for the two lattices of periods and the section. -/
def PeriodStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V),
    (∀ (μ : V →ₗ[ℝ] ℝ) (c : ℝ), AffinePeriod Λ μ c ↔
      μ ∈ periods Λ ∧ ∃ n : ℤ, c = n * (2 * π)) ∧
    (∀ l m : V →ₗ[ℝ] ℂ, point Λ l = point Λ m ↔
      ∀ x : Λ, ∃ n : ℤ, l x - m x = n * (2 * π * I)) ∧
    (∀ c d : ℂ, scalar c = scalar d ↔ ∃ n : ℤ, c - d = n * (2 * π * I)) ∧
    (∀ (x : Λ) (l : V →ₗ[ℝ] ℂ), sectionAt x (point Λ l) = (point Λ l, scalar (-l x))) ∧
    (∀ (x : Λ) (μ : V →ₗ[ℝ] ℝ), μ ∈ periods Λ → AffinePeriod Λ μ (-μ x))

/-- Changing the lattice point multiplies by a Laurent unit. Even the
collection of individual clearing denominators stays unchanged. -/
def ChangePointStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    (φ : AffineTorus Λ → ℂ) (x y : Λ),
    (∀ p, stripped φ y p = stripped φ x p * monomial (x - y) p.1) ∧
    (∀ D, DescendsOn D φ x ↔ DescendsOn D φ y) ∧
    (DescendsOn Set.univ φ x → ∀ t, coefficient φ x t = φ (sectionAt x t)) ∧
    (IsPolynomialAt φ x ↔ IsPolynomialAt φ y) ∧
    (∀ d, ClearsAt φ x d ↔ ClearsAt φ y d) ∧
    (IsRationalAt φ x ↔ IsRationalAt φ y) ∧
    (∀ {ι : Type v} (coroot : ι → V), HasCorootPolesAt coroot φ x ↔ HasCorootPolesAt coroot φ y)

def AffineRationalStatement : Prop := PeriodStatement.{u} ∧ ChangePointStatement.{u,v}

end Langlands.Stabilization.Local.Spectral
