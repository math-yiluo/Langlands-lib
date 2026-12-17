import Langlands.Algebra.ExteriorSocle

/-! # Cup products and freeness over an exterior algebra -/

universe u v w z t

namespace Langlands.Algebra

/-- When the exterior operators are coefficients of a multiplicative
pullback, a unit in the image of the top operator suffices for freeness. -/
def ExteriorCupFreenessStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (I : Type z) [LinearOrder I] [Fintype I] (b : Module.Basis I F V)
    (R : Type w) [Ring R] [Algebra F R] [Module (ExteriorAlgebra F V) R]
    [IsScalarTower F (ExteriorAlgebra F V) R] [Module.Finite F R]
    (S : Type t) [Ring S] (α p : R →+* S) (c : Finset I → S),
    c ∅ = 1 →
    Function.Injective (fun f : Finset I → R => ∑ s, c s * p (f s)) →
    (∀ x : R, α x = ∑ s, c s * p (b.ExteriorAlgebra s • x)) →
    (∃ y : R, IsUnit (b.ExteriorAlgebra Finset.univ • y)) →
    Module.Free (ExteriorAlgebra F V) R

end Langlands.Algebra
