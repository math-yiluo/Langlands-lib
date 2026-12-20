import Langlands.Endoscopy.Nonstandard.DualCenterCoefficient

/-! # The coefficient square for nonstandard global splitting -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.Nonstandard

/-- MW VII.9.4 (2)–(3) in fixed dual centre coordinates. The indices `2` and `1`
follow the direction of the dual maps. The two vertical maps have the same source
and target types because the roots have already been matched. -/
def NonstandardSplittingStatement : Prop :=
  ∀ {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) (N : D.Clearing)
    {U : Type*} [Fintype U] {H J Ψ : U → Type*}
    [∀ v, Group (H v)] [∀ v, Finite (H v)] [∀ v, Finite (J v)] [∀ v, Fintype (Ψ v)]
    (L : ∀ v, DualCenterData (H v) (J v) (Ψ v)) (P : ∀ v, (L v).Clearing)
    (q₂ q₁ : D.fixedCenter →* (∀ v, (L v).fixedCenter)),
    (∀ v, (P v).n = N.n) →
    Function.Surjective q₂ → Finite q₂.ker →
    (∀ z v, (P v).jHat (q₂ z v) = q₁ (N.jHat z) v) →
    Function.Surjective q₁ ∧ Finite q₁.ker ∧
    D.rank = ∑ v, (L v).rank ∧
    (Nat.card q₂.ker : ℚ) * (∏ v, (P v).coefficient) = N.coefficient * Nat.card q₁.ker ∧
    ∀ d : ℝ, (d / Nat.card q₁.ker) * (∏ v, ((P v).coefficient : ℝ)) =
      (N.coefficient : ℝ) * (d / Nat.card q₂.ker)

end Langlands.Stabilization.Descent
