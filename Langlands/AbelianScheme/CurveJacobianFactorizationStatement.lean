import Langlands.AbelianScheme.CurveJacobianPair

/-! # Maps from `C ×_k C` vanishing on the diagonal factor through the Jacobian -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- Every `k`-morphism `φ : C ×_k C ⟶ B` to an abelian variety `B` over `k` that vanishes on
the diagonal factors through the Jacobian: for a smooth proper geometrically connected curve
`c : C ⟶ Spec k` over a field with a Jacobian pair `(J, F)` (`IsCurveJacobianPair c J F`),
where `F` is the map `(P₁, P₂) ↦ [P₁] - [P₂]`, there is a homomorphism `f : J ⟶ B` with
`F ≫ f = φ`. Here `C ×_k C` lies over `k` through the first projection, and "vanishing on the
diagonal" means that the diagonal `C ⟶ C ×_k C` followed by `φ` is the structure morphism of
`C` followed by the unit section of `B`. This is the existence half of Milne, *Jacobian
varieties*, Proposition 6.4 and Remark 6.5. -/
def CurveJacobianFactorizationStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
    (J : AbelianScheme (Spec (.of k))) (F : pullback c c ⟶ J.X.left),
    IsCurveJacobianPair c J F →
      ∀ (B : AbelianScheme (Spec (.of k))) (φ : pullback c c ⟶ B.X.left),
        φ ≫ B.X.hom = pullback.fst c c ≫ c →
        pullback.diagonal c ≫ φ = c ≫ η[B.X].left → ∃ f : J ⟶ B, F ≫ hom f = φ

end Langlands.AbelianScheme
