import Langlands.Endoscopy.ECR.PairRestriction
import Langlands.Endoscopy.ECR.AubertDerivative

/-! # The isolated length-one case of the Aubert calculation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe u v a
variable {W : Type u} {U : Type a}

/-- In the discrete parameter left after removing all pairs, the full
positive derivatives vanish and each length-one multiplicity is at most one. -/
def InitialDiscrete (S : DerivativeSystem W) (t : S.Rep) : Prop :=
  (∀ c, (S.param t).count (c,1) ≤ 1) ∧
  ∀ c d, 2 ≤ d → (c,d) ∈ S.param t →
    (S.param t).count (c,d) ≤ 1 ∧ S.deriv c d t = none

/-- Removal of a pair on the isolated line, and the splitting and
alternating formulas when the class `b` is absent from the smaller group. -/
structure InitialRankOne (S : DerivativeSystem W) (j : S.Rep ↪ U) (a : Equiv.Perm U)
    (b : W) (F I : Module.End ℕ (U →₀ ℕ)) : Prop where
  remove : ∀ σ, (∀ d, (b,d) ∈ S.param σ → d = 1) →
    0 < (S.param σ).count (b,1) → Even ((S.param σ).count (b,1)) →
    (∀ c, c ≠ b → (S.param σ).count (c,1) ≤ 1) →
    (∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none) →
    ∃ t, single (j σ) 1 ≤ I (single (j t) 1)
  split : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
    ∃ x y, I (single (j t) 1) = single (j x) 1 + single (j y) 1 ∧
      S.gen x b 1 = -S.gen y b 1 ∧
      single (j t) 1 ≤ F (single (j x) 1) ∧ single (j t) 1 ≤ F (single (j y) 1)
  alternating : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
    ∀ σ, single (j σ) 1 ≤ I (single (j t) 1) →
      single (j σ) 1 + single (a (j σ)) 1 = I (F (single (j σ) 1))

/-- A class supported only at length one with even positive multiplicity
acquires the opposite generator value after Aubert duality when all other
classes have been reduced. -/
def InitialExchangeStatement : Prop :=
  ∀ {W : Type u} {U : Type a} (S : DerivativeSystem.{u,v} W) (j : S.Rep ↪ U)
    (a : Equiv.Perm U) (b : W) (F I : Module.End ℕ (U →₀ ℕ)),
    S.Criterion →
    (∀ t, PairRestriction S j t I (Multiset.replicate 2 (b,1))) →
    AubertDerivative a I I → InitialRankOne S j a b F I →
    ∀ σ, (∀ d, (b,d) ∈ S.param σ → d = 1) →
    0 < (S.param σ).count (b,1) → Even ((S.param σ).count (b,1)) →
    (∀ c, c ≠ b → (S.param σ).count (c,1) ≤ 1) →
    (∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none) →
    ∃ τ, j τ = a (j σ) ∧ S.param τ = S.param σ ∧ S.gen τ b 1 = -S.gen σ b 1

end Langlands.Endoscopy.CoTempered
