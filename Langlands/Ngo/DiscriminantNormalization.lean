import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Order

/-! # Discriminant and mass normalizations on the formal disc -/

noncomputable section
namespace Langlands.Ngo

/-- The inverse of the positive square root of `q ^ d`, written using integral powers. -/
def discriminantFactor (q d : ℕ) : ℝ := ((Real.sqrt (q : ℝ)) ^ d)⁻¹

/-- Pullback of the discriminant identity up to a unit gives the local exponent and
relates the two orbital normalizations and the common-volume mass comparison. -/
def DiscriminantNormalizationStatement : Prop :=
  ∀ (k : Type*) [Field k] [Fintype k] (g h r : PowerSeries k),
    g ≠ 0 → Associated g (h * r ^ 2) →
    let q := Fintype.card k
    let dG := g.order.toNat
    let dH := h.order.toNat
    let e := r.order.toNat
    let ΔG := discriminantFactor q dG
    let ΔH := discriminantFactor q dH
    h ≠ 0 ∧ r ≠ 0 ∧ dG = dH + 2 * e ∧ ΔH / ΔG = (q : ℝ) ^ e ∧
      ∀ (Oκ SO : ℂ),
        ((ΔG : ℂ) * Oκ = (ΔH : ℂ) * SO ↔ Oκ = (q : ℂ) ^ e * SO) ∧
        ∀ (V : ℝ), 0 < V →
          ((V : ℂ) * Oκ = (q : ℂ) ^ e * ((V : ℂ) * SO) ↔ Oκ = (q : ℂ) ^ e * SO)

end Langlands.Ngo
