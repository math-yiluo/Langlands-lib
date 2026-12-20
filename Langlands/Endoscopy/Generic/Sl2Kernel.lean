import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Kernel dimension of the raising operator -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module

/-- The weights zero and one count the highest vectors of a finite-dimensional
triple, including triples with both even and odd weights. -/
def Sl2KernelStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (E H L : Module.End F V), IsNilpotent E → E * L - L * E = H →
    H * E - E * H = (2 : F) • E → H * L - L * H = -((2 : F) • L) →
    let W := fun j : ℤ => H.eigenspace (j : F)
    finrank F (LinearMap.ker E) = finrank F (W 0) + finrank F (W 1)

end Langlands.Endoscopy.Generic
