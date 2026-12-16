import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # The height bound in Ngô, §1.1, printed p. 8 -/

set_option autoImplicit false
noncomputable section

universe u v w z

namespace Langlands.Ngo

section

variable {ι : Type v} {X : Type w} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y}

/-- One plus the maximum root height for nonempty root systems.
For a torus we use the empty supremum, so the bound is zero. -/
def coxeterBound (b : P.Base) [Finite ι] : ℕ :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup fun i => (b.height i + 1).toNat

/-- Ngô's standing characteristic hypothesis, allowing characteristic zero. -/
def GoodCharacteristic (k : Type u) [Field k] (b : P.Base) [Finite ι] : Prop :=
  ringChar k = 0 ∨ 2 * coxeterBound b < ringChar k

end

/-- Finiteness and invertibility of the Weyl order in the stated characteristic. -/
def WeylOrderUnitStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → Finite P.weylGroup ∧ IsUnit (Nat.card P.weylGroup : k)

end Langlands.Ngo
