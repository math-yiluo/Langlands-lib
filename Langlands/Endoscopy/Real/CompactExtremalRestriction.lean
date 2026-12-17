import Langlands.Endoscopy.Real.CompactExtremalCoefficient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-! # Distributional inputs for compact Fourier extraction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.CompactExtremal

open MeasureTheory Filter Topology
open scoped ContDiff

abbrev Angles (n : ℕ) := Fin n → ℝ
abbrev Point (n : ℕ) := Fin n → ℂ
abbrev FunctionOnTorus (n : ℕ) := Angles n → ℂ
abbrev Functional (n : ℕ) := FunctionOnTorus n →ₗ[ℂ] ℂ

variable {n : ℕ}

def circlePoint (x : Angles n) : Point n := fun i => Complex.exp (x i * Complex.I)

def Regular (z : Point n) : Prop :=
  (∀ i, ‖z i‖ = 1) ∧ Function.Injective (fun i => z i ^ 2)

def monomial (v : Weight n) (z : Point n) : ℂ := ∏ i, z i ^ v i

def alternant (v : Weight n) (z : Point n) : ℂ :=
  (Matrix.of fun i j => z i ^ v j).det

def wall (d : ℕ) (z : Point n) : ℂ :=
  ∏ p : Root n, (1 - (z p.val.1 / z p.val.2) ^ d)

/-- Regular expression before multiplication, with the phase omitted. -/
def regularRatio (m : Weight n) (z : Point n) : ℂ :=
  (∏ i, z i) ^ (n-1) * alternant m z / alternant (2 • rho n) z

def polynomial (m : Weight n) (z : Point n) : ℂ :=
  monomial (rho n) z * alternant m z * wall 1 z

/-- On an angular test the opposite frequency extracts the coefficient at `v`. -/
def probe (L : ℕ) (v : Weight n) : FunctionOnTorus n := fun x =>
  wall 2 (circlePoint x) ^ L * monomial (-v) (circlePoint x)

def SmoothPeriodic (f : FunctionOnTorus n) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ (x : Angles n) (k : Weight n),
    f (fun i => x i + 2 * Real.pi * (k i : ℝ)) = f x

def OffWalls (f : FunctionOnTorus n) : Prop :=
  ∀ x : Angles n, ¬ Regular (circlePoint x) → ∀ᶠ y in 𝓝 x, f y = 0

/-- Normalized Lebesgue integral on one fundamental cube. -/
def average (f : FunctionOnTorus n) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ n)⁻¹ *
    ∫ x in Set.Icc (0 : Angles n) (fun _ => 2 * Real.pi), f x

/-- Use a common bound `B` on all derivatives through `d`, including the function. -/
def OrderAtMost (T : Functional n) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : FunctionOnTorus n), SmoothPeriodic f →
    ∀ B : ℝ, 0 ≤ B → (∀ j : ℕ, j ≤ d → ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      ‖T f‖ ≤ C * B

def orderBound (n : ℕ) : ℕ := Fintype.card (Root n) + n + 1

def clearingPower (n : ℕ) : ℕ := orderBound n + 1

/-- The degree of the compact Weyl dimension polynomial suffices. -/
def Growth (a : Weight n → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖a k‖ ≤ C * (1 + ∑ i, |(k i : ℝ)|) ^ Fintype.card (Root n)

/-- One copy of `D` is already inserted here, leaving `L` for the probes. -/
def term (a : Weight n → ℂ) (f : FunctionOnTorus n) (k : Weight n) : ℂ :=
  a k * average (fun x => wall 2 (circlePoint x) * alternant (k + rho n) (circlePoint x) * f x)

def Expansion (a : Weight n → ℂ) (T : Functional n) : Prop :=
  ∀ f, SmoothPeriodic f → HasSum (term a f) (T f)

/-- The analytic restriction on the regular open set. The right side only
    uses the regular values of the twisted character. -/
def RegularRestriction (a : Weight n → ℂ) (χ : Point n → ℂ) : Prop :=
  ∀ f, SmoothPeriodic f → OffWalls f → HasSum (term a f)
    (average fun x => wall 2 (circlePoint x) * alternant (rho n) (circlePoint x) *
      χ (circlePoint x) * f x)

/-- Distributional Fourier construction, independent of any regular character. -/
def SeriesStatement : Prop :=
  ∀ (n : ℕ) (a : Weight n → ℂ), Growth a → ∃ T : Functional n,
    Expansion a T ∧ OrderAtMost T (orderBound n) ∧
    ∀ (L : ℕ) (v : Weight n), T (probe L v) = spectralCoeff L a v

/-- Killing an arbitrary finite-order error carried by the walls. -/
def WallExtensionStatement : Prop :=
  ∀ (n d : ℕ) (T : Functional n) (F : FunctionOnTorus n),
    OrderAtMost T d → SmoothPeriodic F →
    (∀ f, SmoothPeriodic f → OffWalls f → T f = average (fun x => F x * f x)) →
    ∀ (L : ℕ), d < L → ∀ v : Weight n,
      T (probe L v) = average (fun x => F x * probe L v x)

/-- Vandermonde cancellation on the regular locus and ordinary compact Fourier
    integration of the resulting polynomial. -/
def PolynomialStatement : Prop :=
  ∀ (n : ℕ) (m : Weight n),
    (∀ z : Point n, Regular z → alternant (2 • rho n) z ≠ 0 ∧
      wall 2 z * alternant (rho n) z * regularRatio m z = polynomial m z) ∧
    ∀ c : ℂ, SmoothPeriodic (fun x => c * polynomial m (circlePoint x)) ∧
      ∀ (L : ℕ) (v : Weight n),
        average (fun x => c * polynomial m (circlePoint x) * probe L v x) =
          c * geometricCoeff L m v

/-- Passage from the regular character formula to all cleared frequencies.
    No integration of a singular quotient over the walls is required. -/
theorem compareCoefficients (hs : SeriesStatement) (hw : WallExtensionStatement)
    (hp : PolynomialStatement) (m : Weight n) (a : Weight n → ℂ) (χ : Point n → ℂ)
    (c : ℂ) (hg : Growth a) (hr : RegularRestriction a χ)
    (he : ∀ z, Regular z → χ z = c * regularRatio m z) (v : Weight n) :
    spectralCoeff (clearingPower n) a v = c * geometricCoeff (clearingPower n) m v := by
  obtain ⟨T, ht, ho, hcoef⟩ := hs n a hg
  obtain ⟨hc, hpoly⟩ := hp n m
  obtain ⟨hsm, hav⟩ := hpoly c
  rw [← hcoef, ← hav]
  refine hw n (orderBound n) T _ ho hsm ?_ _ (Nat.lt_succ_self _) v
  intro f hf hoff
  refine ((ht f hf).unique (hr f hf hoff)).trans ?_
  apply congrArg average
  funext x
  by_cases hx : Regular (circlePoint x)
  · rw [he _ hx, ← (hc _ hx).2]
    ring
  · rw [(hoff x hx).self_of_nhds, mul_zero, mul_zero]

end Langlands.Endoscopy.Real.CompactExtremal
