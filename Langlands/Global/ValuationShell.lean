import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! # From valuation shells to ideal boxes -/

noncomputable section

open scoped Classical

namespace Langlands.Global.IdealCount

universe u

/-- Additive mass of a product of prime powers with exponents `b`, where
`q i` is the reciprocal of the residue cardinality at coordinate `i`. -/
def powerMass {W : Type u} [Fintype W] (q : W → ℝ) (b : W → ℕ) : ℝ :=
  ∏ i, q i ^ b i

/-- Additive mass of the corresponding exact valuation shell. -/
def shellMass {W : Type u} [Fintype W] (q : W → ℝ) (b : W → ℕ) : ℝ :=
  ∏ i, q i ^ b i * (1 - q i)

/-- Expand a shell function minus the constant one into upper orthants.
The correction preserves the integral and has controlled absolute mass. -/
def ValuationShellStatement : Prop :=
  ∀ {W : Type u} [Fintype W] (q : W → ℝ), (∀ i, 0 ≤ q i) → (∀ i, q i ≤ 1 / 2) →
    HasSum (shellMass q) 1 ∧
    ∀ (H : (W → ℕ) → ℝ) (m : ℝ), HasSum (fun b => H b * shellMass q b) m →
      ∃ (A : Type u) (e : A → W → ℕ) (d : A → ℝ),
        HasSum (fun a => d a * powerMass q (e a)) (m - 1) ∧
        (∑' a, ‖d a * powerMass q (e a)‖) ≤
          3 ^ Fintype.card W * ∑' b, ‖(H b - 1) * shellMass q b‖ ∧
        ∀ y : W → ℕ, HasSum (fun a => if e a ≤ y then d a else 0) (H y - 1)

end Langlands.Global.IdealCount
