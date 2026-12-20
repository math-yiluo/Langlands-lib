import Langlands.Endoscopy.CoTempered.InitialAscent
import Langlands.Endoscopy.CoTempered.InitialSegments

/-! # Tempered derivatives along several Weil classes in the initial case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u v a
variable {W : Type u} {U : Type a}

/-- Vanishing and multiplicity hypotheses away from length one. -/
def InitialReduced (S : DerivativeSystem W) (σ : S.Rep) : Prop :=
  ∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
    (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none

/-- Highest derivative at zero on a reduced parameter. The coefficient
is for the ordinary power of the Jacquet operator. -/
def InitialZero (S : DerivativeSystem W) (j : S.Rep ↪ U)
    (F : Module.End ℕ (U →₀ ℕ)) (b : W) : Prop :=
  ∀ σ, InitialReduced S σ → (b,1) ∈ S.param σ → (∀ d, (b,d) ∈ S.param σ → Odd d) →
    let k := (S.param σ).count (b,1) / 2
    ∃ r n, S.param r + Multiset.replicate (2*k) (b,1) = S.param σ ∧
      (∀ c d, (c,d) ∈ S.param r → S.gen r c d = S.gen σ c d) ∧ 0 < n ∧
      (F ^ k) (Finsupp.single (j σ) 1) = Finsupp.single (j r) n ∧
      (F ^ (k+1)) (Finsupp.single (j σ) 1) = 0

/-- Number of positive derivatives following the derivatives at zero. -/
def initialHeight (φ : Multiset (W × ℕ)) (b : W) : ℕ :=
  if b ∈ initialEven φ then initialY φ b else 0

/-- Blocks lost in the composed derivatives for one Weil class. -/
def initialLoss (φ : Multiset (W × ℕ)) (b : W) : Multiset (W × ℕ) :=
  let k := φ.count (b,1) / 2
  if b ∈ initialEven φ then Multiset.replicate (2*k-1) (b,1) + {(b,2*initialY φ b+1)}
  else Multiset.replicate (2*k) (b,1)

/-- The product of Jacquet operators, written in multiplication order.
The last class in the list is processed first. -/
def initialProcess (D : W → ℕ → Module.End ℕ (U →₀ ℕ)) (φ : Multiset (W × ℕ)) :
    List W → Module.End ℕ (U →₀ ℕ)
  | [] => 1
  | b :: l => ascentJacquet D b (φ.count (b,1) / 2) (initialHeight φ b) * initialProcess D φ l

/-- The tempered derivative reduction underlying Lemma 7.2.2(2), for any
sublist of distinct classes occurring at length one. -/
def InitialReductionStatement : Prop :=
  ∀ {W : Type u} {U : Type a} (S : DerivativeSystem.{u,v} W) (j : S.Rep ↪ U)
    (D : W → ℕ → Module.End ℕ (U →₀ ℕ)), S.Criterion →
    (∀ σ σ' b d, 3 ≤ d → (S.param σ).count (b,d) = 1 → S.deriv b d σ = some σ' →
      D b d (Finsupp.single (j σ) 1) = Finsupp.single (j σ') 1) →
    ∀ (σ : S.Rep) (l : List W), l.Nodup → (∀ b ∈ l, (b,1) ∈ S.param σ) →
    (∀ b ∈ l, InitialZero S j (D b 1) b) →
    (∀ b d, (b,1) ∈ S.param σ → (b,d) ∈ S.param σ → Odd d) →
    (∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none) →
    ∃ τ m, 0 < m ∧
      initialProcess D (S.param σ) l (Finsupp.single (j σ) 1) = Finsupp.single (j τ) m ∧
      S.param τ + (∑ b ∈ l.toFinset, initialLoss (S.param σ) b) = S.param σ ∧
      (∀ c d, (c,d) ∈ S.param τ → S.gen τ c d =
        if c ∈ l ∧ c ∈ initialEven (S.param σ) then -S.gen σ c d else S.gen σ c d) ∧
      (∀ b ∈ l, (S.param τ).count (b,1) ≤ 1) ∧
      ∀ c d, 2 ≤ d → (c,d) ∈ S.param τ →
        (S.param τ).count (c,d) ≤ 1 ∧ S.deriv c d τ = none

end Langlands.Endoscopy.CoTempered
