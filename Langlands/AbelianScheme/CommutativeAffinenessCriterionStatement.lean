import Langlands.AbelianScheme.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Statement: commutative algebraic groups without abelian variety quotients are affine -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A smooth connected commutative algebraic group over an algebraically closed
field all of whose homomorphisms to abelian varieties are zero is affine. -/
def CommutativeAffinenessCriterionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (G : CommGroupScheme (Spec (CommRingCat.of k))),
    Smooth G.X.hom → QuasiCompact G.X.hom → ConnectedSpace G.X.left →
    (∀ (A : AbelianScheme (Spec (CommRingCat.of k))) (f : G ⟶ A.toCommGroupScheme),
      f = 0) →
      IsAffineHom G.X.hom

end Langlands.AbelianScheme
