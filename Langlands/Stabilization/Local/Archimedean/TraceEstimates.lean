import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Uniform discriminant losses in the symmetric local trace formula -/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean
universe t u x y

/-- Positive discriminant scale on a family of tests and the cone of
finite sums of nonnegative seminorms used to control them. -/
structure TraceControl (T : Type t) where
  δ : T → ℝ
  pos : ∀ a, 0 < δ a
  bounded : ∃ M : ℝ, 0 < M ∧ ∀ a, δ a ≤ M
  semi : Set (T → ℝ)
  nonneg : ∀ p ∈ semi, ∀ a, 0 ≤ p a
  zero : (fun _ => 0) ∈ semi
  add : ∀ p ∈ semi, ∀ q ∈ semi, (fun a => p a + q a) ∈ semi
  mul : ∀ c : ℝ, 0 ≤ c → ∀ p ∈ semi, (fun a => c * p a) ∈ semi

namespace TraceControl
variable {T : Type t} {U : Type u} (P : TraceControl T)

/-- The discriminant comparison and the seminorm estimate for pullback,
allowing a separate loss for each seminorm as in IX.8.4 (5). -/
def Controls (Q : TraceControl U) (r : T → U) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ a, P.δ a ≤ c * Q.δ (r a)) ∧
  ∀ p ∈ Q.semi, ∃ k : ℕ, ∃ q ∈ P.semi, ∀ a, P.δ a ^ k * p (r a) ≤ q a

variable {X : Type x} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Condition (ii) in derivative norm form, together with smoothness (i). -/
def Rapid (u : T → X → ℂ) : Prop :=
  (∀ a, ContDiff ℝ ∞ (u a)) ∧
  ∀ N n : ℕ, ∃ d : ℕ, ∃ p ∈ P.semi, ∀ a ξ,
    P.δ a ^ d * (1 + ‖ξ‖) ^ N * ‖iteratedFDeriv ℝ n (u a) ξ‖ ≤ p a

end TraceControl

/-- Stability of IX.8.4 (i)–(ii) under linear combinations, changes of
test function, and affine isometries of spectral coordinates. -/
def TraceEstimatesStatement : Prop :=
  ∀ {T : Type t} (P : TraceControl T) {X : Type x} [NormedAddCommGroup X] [NormedSpace ℝ X],
    (∃ V : Submodule ℂ (T → X → ℂ), ∀ u, u ∈ V ↔ P.Rapid u) ∧
    (∀ {U : Type u} (Q : TraceControl U) (r : T → U), P.Controls Q r →
      ∀ u : U → X → ℂ, Q.Rapid u → P.Rapid (u ∘ r)) ∧
    (∀ {Y : Type y} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (b : Y)
      (u : T → Y → ℂ), P.Rapid u → P.Rapid (fun a ξ => u a (e ξ + b))) ∧
    (∀ [MeasurableSpace X] [BorelSpace X] (μ : Measure X),
      (∃ N : ℕ, Integrable (fun ξ : X => ((1 + ‖ξ‖) ^ N)⁻¹) μ) →
      ∀ u : T → X → ℂ, P.Rapid u → ∀ a,
        Continuous (u a) ∧ Integrable (u a) μ ∧ ∃ M : ℝ, ∀ ξ, ‖u a ξ‖ ≤ M)

end Langlands.Stabilization.Local.Archimedean
