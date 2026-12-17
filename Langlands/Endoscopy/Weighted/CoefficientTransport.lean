import Langlands.Endoscopy.Nonstandard.LatticeCoefficient

/-! # The nonstandard coefficient under a change of splitting quotient -/

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- Equality of the images on the first rational character space suffices for comparing
both fixed integral coroot lattices, the good primes and the scalar on the second integral. -/
def CoefficientTransportStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ Δ : Type*} [Group Γ] [Finite Γ] [Group Δ] [Finite Δ]
    (ρ : CommonAction ψ Γ) (σ : CommonAction ψ Δ) (M : LeviPair ρ) (N : LeviPair σ) : Prop :=
  Set.range (fun g => (ρ.first g).weightEquiv.baseChange ℤ ℚ _ _) =
    Set.range (fun d => (σ.first d).weightEquiv.baseChange ℤ ℚ _ _) →
  M.first = N.first → M.second = N.second →
  (∀ S, invariantCoroots A ρ.first S = invariantCoroots A σ.first S) ∧
  (∀ T, invariantCoroots B ρ.second T = invariantCoroots B σ.second T) ∧
  (∀ (p : ℕ) [Fact p.Prime], ρ.GoodAt p ↔ σ.GoodAt p) ∧
  ρ.coefficient M = σ.coefficient N

end Langlands.Endoscopy.Weighted
