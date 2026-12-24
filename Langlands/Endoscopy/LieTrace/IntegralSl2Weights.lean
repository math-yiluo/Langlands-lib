import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Integral weights for the Cartan operator of an sl₂ action -/

namespace Langlands.Endoscopy.LieTrace
open Module
universe u v

/-- In characteristic zero the Cartan operator of any finite-dimensional
`sl₂` action has a spanning family of rational eigenvectors of integral weights. -/
def IntegralSl2WeightsStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (E B H : End k V),
    E * B = B * E + H → H * E = E * H + (2 : k) • E → H * B = B * H - (2 : k) • B →
    (⨆ m : ℤ, H.eigenspace (m : k)) = ⊤

end Langlands.Endoscopy.LieTrace
