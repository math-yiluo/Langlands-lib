import Langlands.Endoscopy.CoTempered.NeighborSign
import Langlands.Endoscopy.Packet.CuspidalDerivative

/-! # Increasing positive derivatives after the exponent-zero derivative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u v a

/-- The ordinary Jacquet operators at zero (repeated `k` times), then at
`1, …, y`, with the operator for exponent `i` indexed by `2*i+1`. -/
def ascentJacquet {W : Type u} {U : Type a} (D : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (b : W) (k : ℕ) : ℕ → Module.End ℕ (U →₀ ℕ)
  | 0 => D b 1 ^ k
  | y+1 => D b (2*y+3) * ascentJacquet D b k y

/-- The derivative calculation for one class of even positive multiplicity
at length one in the proof of Atobe–Mínguez, Proposition 5.4. The hypothesis
at zero retains the actual coefficient `m` of the ordinary derivative. -/
def InitialAscentStatement : Prop :=
  ∀ {W : Type u} {U : Type a} (S : DerivativeSystem.{u,v} W) (j : S.Rep ↪ U)
    (D : W → ℕ → Module.End ℕ (U →₀ ℕ)), S.Criterion →
    (∀ σ σ' b d, 3 ≤ d → (S.param σ).count (b,d) = 1 → S.deriv b d σ = some σ' →
      D b d (Finsupp.single (j σ) 1) = Finsupp.single (j σ') 1) →
    ∀ (σ σ₀ : S.Rep) (b : W) (k y m : ℕ), 0 < k → 0 < m →
    (S.param σ).count (b,1) = 2*k →
    (b,2*y+1) ∈ S.param σ → (∀ d, (b,d) ∈ S.param σ → Odd d ∧ d ≤ 2*y+1) →
    (∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none) →
    (D b 1 ^ k) (Finsupp.single (j σ) 1) = Finsupp.single (j σ₀) m →
    S.param σ₀ + Multiset.replicate (2*k) (b,1) = S.param σ →
    (∀ c d, (c,d) ∈ S.param σ₀ → S.gen σ₀ c d = S.gen σ c d) →
    ∃ τ, ascentJacquet D b k y (Finsupp.single (j σ) 1) = Finsupp.single (j τ) m ∧
      S.param τ + Multiset.replicate (2*k-1) (b,1) + {(b,2*y+1)} = S.param σ ∧
      (∀ c d, (c,d) ∈ S.param τ → S.gen τ c d = if c = b then -S.gen σ c d else S.gen σ c d) ∧
      (∀ c d, 2 ≤ d → (c,d) ∈ S.param τ →
        (S.param τ).count (c,d) ≤ 1 ∧ S.deriv c d τ = none)

end Langlands.Endoscopy.CoTempered
