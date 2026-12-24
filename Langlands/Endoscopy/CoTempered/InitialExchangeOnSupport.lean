import Langlands.Endoscopy.CoTempered.InitialExchange

/-! # Isolated length-one classes on the support of induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe u v a
variable {W : Type u} {U : Type a}

/-- Removal of a pair on the isolated line, and the splitting and
alternating formulas at a constituent of induction from a discrete
member lacking the class `b`. -/
structure InitialRankOneOnSupport (S : DerivativeSystem W) (j : S.Rep ↪ U) (a : Equiv.Perm U)
    (b : W) (F I : Module.End ℕ (U →₀ ℕ)) : Prop where
  remove : ∀ σ, (∀ d, (b,d) ∈ S.param σ → d = 1) →
    0 < (S.param σ).count (b,1) → Even ((S.param σ).count (b,1)) →
    (∀ c, c ≠ b → (S.param σ).count (c,1) ≤ 1) →
    (∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none) →
    ∃ t, single (j σ) 1 ≤ I (single (j t) 1)
  splitAt : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
    ∀ σ, single (j σ) 1 ≤ I (single (j t) 1) →
    ∃ x y, I (single (j t) 1) = single (j x) 1 + single (j y) 1 ∧
      S.gen x b 1 = -S.gen y b 1 ∧
      single (j t) 1 ≤ F (single (j x) 1) ∧ single (j t) 1 ≤ F (single (j y) 1)
  alternating : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
    ∀ σ, single (j σ) 1 ≤ I (single (j t) 1) →
      single (j σ) 1 + single (a (j σ)) 1 = I (F (single (j σ) 1))

/-- The split only needs existence of a constituent in the given spectrum.
If a membership inequality is already in context it supplies that witness. -/
theorem InitialRankOneOnSupport.split {S : DerivativeSystem W} {j : S.Rep ↪ U} {a : Equiv.Perm U}
    {b : W} {F I : Module.End ℕ (U →₀ ℕ)} (R : InitialRankOneOnSupport S j a b F I)
    (t : S.Rep) (ht : InitialDiscrete S t) (hb : ∀ d, (b,d) ∉ S.param t)
    (occ : ∃ σ, single (j σ) 1 ≤ I (single (j t) 1) := by exact ⟨_, by assumption⟩) :
    ∃ x y, I (single (j t) 1) = single (j x) 1 + single (j y) 1 ∧
      S.gen x b 1 = -S.gen y b 1 ∧
      single (j t) 1 ≤ F (single (j x) 1) ∧ single (j t) 1 ≤ F (single (j y) 1) :=
  occ.elim (R.splitAt t ht hb)

/-- A class supported only at length one with even positive multiplicity
acquires the opposite generator value after Aubert duality when all other
classes have been reduced. -/
def InitialExchangeOnSupportStatement : Prop :=
  ∀ {W : Type u} {U : Type a} (S : DerivativeSystem.{u,v} W) (j : S.Rep ↪ U)
    (a : Equiv.Perm U) (b : W) (F I : Module.End ℕ (U →₀ ℕ)),
    S.Criterion →
    (∀ t, PairRestriction S j t I (Multiset.replicate 2 (b,1))) →
    AubertDerivative a I I → InitialRankOneOnSupport S j a b F I →
    ∀ σ, (∀ d, (b,d) ∈ S.param σ → d = 1) →
    0 < (S.param σ).count (b,1) → Even ((S.param σ).count (b,1)) →
    (∀ c, c ≠ b → (S.param σ).count (c,1) ≤ 1) →
    (∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none) →
    ∃ τ, j τ = a (j σ) ∧ S.param τ = S.param σ ∧ S.gen τ b 1 = -S.gen σ b 1

end Langlands.Endoscopy.CoTempered
