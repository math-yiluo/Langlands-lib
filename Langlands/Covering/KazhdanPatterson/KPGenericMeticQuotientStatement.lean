import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Representation.Whittaker.GeneralLinear

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open HarmonicAnalysis

/-- Meticity passes to generic quotients when the order is prime to every
possible segment length. -/
def KPGenericMeticQuotientStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n] (r' : ℕ),
    (∀ i : ℕ, 1 < i → i ≤ r' + 1 → Nat.Coprime n i) →
  ∀ (A W : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear (r' + 1) F) A)
    (π : Representation ℂ (GeneralLinear (r' + 1) F) W)
    (ψ : UnitaryAdditiveCharacter F),
    IsKPMeticRepresentation n ρ → Whittaker.IsGeneric ψ r' π →
    ∀ q : ρ.IntertwiningMap π, Function.Surjective q → IsKPMeticRepresentation n π

end Langlands.KazhdanPatterson
