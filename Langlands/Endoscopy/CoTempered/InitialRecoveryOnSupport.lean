import Langlands.Endoscopy.CoTempered.InitialRecovery
import Langlands.Endoscopy.CoTempered.InitialExchangeOnSupport

/-! # Initial reconstruction on the support of induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe u v a
variable {W : Type u} {U : Type a}

/-- Packet and Jacquet rules with splitting only at an occurring constituent. -/
structure InitialRecoveryRulesOnSupport (S : DerivativeSystem W) (j : S.Rep ↪ U) (a : Equiv.Perm U)
    (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)) (I : W → Module.End ℕ (U →₀ ℕ))
    (φ : Multiset (W × ℕ)) : Prop where
  criterion : S.Criterion
  full : ∀ σ σ' b d, 3 ≤ d → (S.param σ).count (b,d) = 1 → S.deriv b d σ = some σ' →
    D b d (single (j σ) 1) = single (j σ') 1
  zero : ∀ b ∈ initialOnes φ, InitialZero S j (D b 1) b
  transport : ∀ b ∈ initialOnes φ, ∀ d, 1 ≤ d → AubertDerivative a (D b d) (D' b d)
  restrict : ∀ b ∈ initialOnes φ, ∀ t, PairRestriction S j t (I b) (Multiset.replicate 2 (b,1))
  commute : ∀ b ∈ initialGaps φ, AubertDerivative a (I b) (I b)
  split : ∀ b ∈ initialGaps φ, InitialRankOneOnSupport S j a b (D b 1) (I b)

/-- Conditional reconstruction of both parts of the standard module and
of all residual generator values in the initial calculation. -/
def InitialRecoveryOnSupportStatement : Prop :=
  ∀ {W : Type u} {U : Type a} (S : DerivativeSystem.{u,v} W) (j : S.Rep ↪ U)
    (a : Equiv.Perm U) (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (I : W → Module.End ℕ (U →₀ ℕ)) (res : U → S.Rep) (seg : U → Multiset (W × ℤ × ℕ)),
    InitialStandardStep S j a D' I res seg →
    ∀ σ, InitialRecoveryRulesOnSupport S j a D D' I (S.param σ) → InitialReduced S σ →
    (∀ b d, (b,1) ∈ S.param σ → (b,d) ∈ S.param σ → Odd d) →
    seg (a (j σ)) = initialStandard (S.param σ) ∧
    S.param (res (a (j σ))) = initialRest (S.param σ) (initialPositive (S.param σ)) ∧
    ∀ b d, (b,d) ∈ S.param (res (a (j σ))) →
      S.gen (res (a (j σ))) b d =
        if b ∈ initialEven (S.param σ) then -S.gen σ b d else S.gen σ b d

end Langlands.Endoscopy.CoTempered
