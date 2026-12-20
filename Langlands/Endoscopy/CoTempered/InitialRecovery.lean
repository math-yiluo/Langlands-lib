import Langlands.Endoscopy.CoTempered.InitialRebuild
import Langlands.Endoscopy.CoTempered.InitialExchange

/-! # Standard data from the initial derivative calculation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe u v a
variable {W : Type u} {U : Type a}

/-- A nontrivial segment with endpoints zero and `y`, recorded by class,
doubled midpoint and length. At height zero there is no such segment. -/
def initialSegment (b : W) (y : ℕ) : Multiset (W × ℤ × ℕ) :=
  if 0 < y then {(b, (y : ℤ), y+1)} else 0

/-- The positive part of the standard data in the initial case. -/
def initialStandard (φ : Multiset (W × ℕ)) : Multiset (W × ℤ × ℕ) :=
  ∑ b ∈ initialPositive φ, {(b, (initialY φ b : ℤ), initialY φ b+1)}

/-- Input from the description of Langlands data by negative derivatives.
The last clause concerns a single class. Counts `n,m` allow undivided
Jacquet operators on positive multiples of an irreducible. -/
structure InitialStandardStep (S : DerivativeSystem W) (j : S.Rep ↪ U) (a : Equiv.Perm U)
    (D' : W → ℕ → Module.End ℕ (U →₀ ℕ)) (I : W → Module.End ℕ (U →₀ ℕ))
    (res : U → S.Rep) (seg : U → Multiset (W × ℤ × ℕ)) : Prop where
  tempered : ∀ t, res (j t) = t ∧ seg (j t) = 0
  fixed : ∀ t, InitialDiscrete S t → a (j t) = j t
  step : ∀ σ τ b k y n m, InitialReduced S σ → InitialReduced S τ →
    (b,1) ∈ S.param σ → (∀ d, (b,d) ∈ S.param σ → Odd d) →
    (S.param τ).count (b,1) ≤ 1 → 0 < n → 0 < m →
    (D' b 1 ^ (k+1)) (single (a (j σ)) 1) = 0 →
    ascentJacquet D' b k y (single (a (j σ)) n) = single (a (j τ)) m →
    seg (a (j σ)) = seg (a (j τ)) + initialSegment b y ∧
    ((I b ^ (k - if 0 < y then 1 else 0)) (single (j (res (a (j τ)))) 1))
      (j (res (a (j σ)))) ≠ 0

/-- Packet and Jacquet input for the classes needed at a given parameter. -/
structure InitialRecoveryRules (S : DerivativeSystem W) (j : S.Rep ↪ U) (a : Equiv.Perm U)
    (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)) (I : W → Module.End ℕ (U →₀ ℕ))
    (φ : Multiset (W × ℕ)) : Prop where
  criterion : S.Criterion
  full : ∀ σ σ' b d, 3 ≤ d → (S.param σ).count (b,d) = 1 → S.deriv b d σ = some σ' →
    D b d (single (j σ) 1) = single (j σ') 1
  zero : ∀ b ∈ initialOnes φ, InitialZero S j (D b 1) b
  transport : ∀ b ∈ initialOnes φ, ∀ d, 1 ≤ d → AubertDerivative a (D b d) (D' b d)
  restrict : ∀ b ∈ initialOnes φ, ∀ t, PairRestriction S j t (I b) (Multiset.replicate 2 (b,1))
  commute : ∀ b ∈ initialGaps φ, AubertDerivative a (I b) (I b)
  split : ∀ b ∈ initialGaps φ, InitialRankOne S j a b (D b 1) (I b)

/-- Conditional reconstruction of both parts of the standard module and
of all residual generator values in the initial calculation. -/
def InitialRecoveryStatement : Prop :=
  ∀ {W : Type u} {U : Type a} (S : DerivativeSystem.{u,v} W) (j : S.Rep ↪ U)
    (a : Equiv.Perm U) (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (I : W → Module.End ℕ (U →₀ ℕ)) (res : U → S.Rep) (seg : U → Multiset (W × ℤ × ℕ)),
    InitialStandardStep S j a D' I res seg →
    ∀ σ, InitialRecoveryRules S j a D D' I (S.param σ) → InitialReduced S σ →
    (∀ b d, (b,1) ∈ S.param σ → (b,d) ∈ S.param σ → Odd d) →
    seg (a (j σ)) = initialStandard (S.param σ) ∧
    S.param (res (a (j σ))) = initialRest (S.param σ) (initialPositive (S.param σ)) ∧
    ∀ b d, (b,d) ∈ S.param (res (a (j σ))) →
      S.gen (res (a (j σ))) b d =
        if b ∈ initialEven (S.param σ) then -S.gen σ b d else S.gen σ b d

end Langlands.Endoscopy.CoTempered
