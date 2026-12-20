import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Integral weights and raising in a nilpotent triple -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module

/-- The weight decomposition and the raising maps for a triple with
nilpotent raising operator, including the zero representation. -/
def Sl2WeightsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {V : Type} [AddCommGroup V] [Module F V]
    (E H L : Module.End F V), IsNilpotent E → E * L - L * E = H →
    H * E - E * H = (2 : F) • E → H * L - L * H = -((2 : F) • L) →
    let W := fun j : ℤ => H.eigenspace (j : F)
    (⨆ j, W j) = ⊤ ∧ iSupIndep W ∧
      (∀ j < (0 : ℤ), Disjoint (W j) (LinearMap.ker E)) ∧
      ∀ j : ℤ, -1 ≤ j → (W j).map E = W (j + 2)

end Langlands.Endoscopy.Generic
