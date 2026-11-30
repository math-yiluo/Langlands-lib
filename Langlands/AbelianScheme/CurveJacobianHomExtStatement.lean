import Langlands.AbelianScheme.CurveJacobianPair

/-! # Homomorphisms out of the Jacobian of a curve are determined by `[P₁] - [P₂]` -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The image of the map `F : C ×_k C ⟶ J`, `(P₁, P₂) ↦ [P₁] - [P₂]`, generates the Jacobian:
for a smooth proper geometrically connected curve `c : C ⟶ Spec k` over a field with a Jacobian
pair `(J, F)` (`IsCurveJacobianPair c J F`), two homomorphisms `f, g : J ⟶ B` to an abelian
variety `B` over `k` with `F ≫ f = F ≫ g` are equal. This is the uniqueness half of Milne,
*Jacobian varieties*, Proposition 6.4 and Remark 6.5. -/
def CurveJacobianHomExtStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
    (J : AbelianScheme (Spec (.of k))) (F : pullback c c ⟶ J.X.left),
    IsCurveJacobianPair c J F →
      ∀ (B : AbelianScheme (Spec (.of k))) (f g : J ⟶ B), F ≫ hom f = F ≫ hom g → f = g

end Langlands.AbelianScheme
