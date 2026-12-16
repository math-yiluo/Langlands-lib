import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Summands and middle subquotients over an exterior algebra -/

namespace Langlands.Algebra

universe u v w

/-- Any direct summand of a finite free exterior module is free. -/
def ExteriorSummandStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V] [Module.Finite F V]
    (M : Type w) [AddCommGroup M] [Module F M] [Module (ExteriorAlgebra F V) M]
    [IsScalarTower F (ExteriorAlgebra F V) M] [Module.Finite F M]
    [Module.Free (ExteriorAlgebra F V) M] (N P : Submodule (ExteriorAlgebra F V) M),
    IsCompl N P → Module.Free (ExteriorAlgebra F V) N

/-- In a finite free exterior module with free outer filtration pieces,
    the intervening subquotient is free. -/
def ExteriorSubquotientStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V] [Module.Finite F V]
    (M : Type w) [AddCommGroup M] [Module F M] [Module (ExteriorAlgebra F V) M]
    [IsScalarTower F (ExteriorAlgebra F V) M] [Module.Finite F M]
    [Module.Free (ExteriorAlgebra F V) M] (K H : Submodule (ExteriorAlgebra F V) M),
    K ≤ H → Module.Free (ExteriorAlgebra F V) K → Module.Free (ExteriorAlgebra F V) (M ⧸ H) →
      Module.Free (ExteriorAlgebra F V) (H ⧸ K.comap H.subtype)

/-- Two forms of permanence of freeness for finite exterior modules. -/
def ExteriorFreenessStatement : Prop :=
  ExteriorSummandStatement.{u,v,w} ∧ ExteriorSubquotientStatement.{u,v,w}

end Langlands.Algebra
