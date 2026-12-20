import Langlands.Endoscopy.CoTempered.FirstDerivative
import Langlands.Representation.Smooth.Contragredient.Definitions
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport

/-! # The GL action in exponent reflection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.AubertLevi

open GeneralLinear

universe u v

/-- Entrywise field transport followed by inverse transpose. -/
def dualAction {E : Type u} [Field E] [TopologicalSpace E] (n : ℕ)
    (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm) :
    GeneralLinear n E ≃ₜ* GeneralLinear n E :=
  (fieldEquiv n c hc hc').trans (inverseTransposeContinuous n E)

/-- The GL action of a longest representative takes a real supercuspidal twist to
the field pullback of its smooth contragredient and negates the real exponent. -/
def GLReflectionStatement : Prop :=
  ∀ {E : Type u} [Field E] (T : LocalFieldData E) {n : ℕ}, 0 < n →
  letI := T.topology
  letI := T.generalLinearTopologicalGroup n
  ∀ (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
    (ρ ρ₀ : SmoothRep.{0,u,v} ℂ (GeneralLinear n E)) (s : ℝ),
    ρ₀.IsIrreducible → IsSupercuspidal ρ₀.representation → IsUnitarizable ρ₀.representation →
    IsDetTwist T ρ.representation ρ₀.representation s →
    let a := dualAction n c hc hc'
    let τ := SmoothRep.pullback a ρ
    let τ₀ := SmoothRep.pullback a ρ₀
    ρ.IsIrreducible ∧ IsSupercuspidal ρ.representation ∧
    τ.IsIrreducible ∧ IsSupercuspidal τ.representation ∧
    τ₀.IsIrreducible ∧ IsSupercuspidal τ₀.representation ∧ IsUnitarizable τ₀.representation ∧
    IsDetTwist T τ.representation τ₀.representation (-s) ∧
    Nonempty (τ.representation.Equiv
      ((smoothContragredient ρ.representation).comp (fieldEquiv n c hc hc').toMonoidHom))

end Langlands.Endoscopy.CoTempered.AubertLevi
