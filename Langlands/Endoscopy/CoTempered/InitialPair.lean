import Langlands.Endoscopy.CoTempered.NeighborSign
import Langlands.Endoscopy.Packet.CuspidalDerivative

/-! # The two extra blocks of odd length in the initial case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u v w a

variable {W : Type u} {U : Type a}

/-- Apply two ordinary derivatives at each exponent from `l` down to one.
The length index for exponent `i` is `2*i+1`. -/
def pairJacquet (D : W → ℕ → Module.End ℕ (U →₀ ℕ)) (b : W) :
    ℕ → Module.End ℕ (U →₀ ℕ)
  | 0 => 1
  | l+1 => pairJacquet D b l * D b (2*l+3) ^ 2

/-- Single-step packet rules from the full derivative at multiplicity two
and the preceding derivative at multiplicity three in the exceptional case. -/
structure InitialPairRules (S : DerivativeSystem.{u,v} W) (j : S.Rep ↪ U)
    (D : W → ℕ → Module.End ℕ (U →₀ ℕ)) : Prop where
  full : ∀ σ σ' b d, 3 ≤ d → (S.param σ).count (b,d) = 2 →
    S.deriv b d σ = some σ' →
    (D b d ^ 2) (Finsupp.single (j σ) 1) = Finsupp.single (j σ') 2
  previous : ∀ σ (φ : Multiset (W × ℕ)) b d, 3 ≤ d →
    S.param σ = φ + Multiset.replicate 2 (b,d) → φ.count (b,d) = 1 →
    S.deriv b d σ = none → ∃ σ',
      (D b d ^ 2) (Finsupp.single (j σ) 1) = Finsupp.single (j σ') 2 ∧
      S.param σ' = φ + Multiset.replicate 2 (b,d-2) ∧
      ∀ c e, (c,e) ∈ φ → S.gen σ' c e = S.gen σ c e

/-- The derivative giving the intermediate tempered representation in
Lemma 7.2.2(3), with the old character, the new generator if needed, and
the positive-length restrictions for the next application of part (2). -/
def InitialPairStatement : Prop :=
  ∀ {W : Type u} {U : Type a} (S : DerivativeSystem.{u,v} W) (j : S.Rep ↪ U)
    (D : W → ℕ → Module.End ℕ (U →₀ ℕ)), S.Criterion → InitialPairRules S j D →
    ∀ T : Setting.{u,v,w} S, T.Inputs →
    (∀ c d, 2 ≤ d → (c,d) ∈ T.φ₀ → T.φ₀.count (c,d) ≤ 1 ∧ S.deriv c d T.σ₀ = none) →
    ∀ π, T.IsHNT π → Odd T.n → ∃ σ',
      pairJacquet D T.b (T.n / 2) (Finsupp.single (j (T.dual π)) 1) =
        Finsupp.single (j σ') (2 ^ (T.n / 2)) ∧
      S.param σ' = T.φ₀ + Multiset.replicate 2 (T.b,1) ∧
      (∀ c e, (c,e) ∈ T.φ₀ → S.gen σ' c e = S.gen (T.dual π) c e) ∧
      ((T.b,1) ∉ T.φ₀ → S.gen σ' T.b 1 = S.gen (T.dual π) T.b T.n) ∧
      ∀ c d, 2 ≤ d → (c,d) ∈ S.param σ' →
        (S.param σ').count (c,d) ≤ 1 ∧ S.deriv c d σ' = none

end Langlands.Endoscopy.CoTempered
