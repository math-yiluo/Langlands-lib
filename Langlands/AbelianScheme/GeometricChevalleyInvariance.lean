import Langlands.AbelianScheme.GeometricChevalley

/-! # Canonicity of the geometric Chevalley quotient and its affine dimension -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Comparison of abelian quotients with smooth connected affine kernel, and
independence of the affine dimension from the choice of quotient. -/
def ChevalleyQuotientUniquenessStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : CommGroupScheme (Spec (CommRingCat.of k))),
    (∀ (A B : AbelianScheme (Spec (CommRingCat.of k)))
      (q : G ⟶ A.toCommGroupScheme) (r : G ⟶ B.toCommGroupScheme),
      IsGeometricChevalleyQuotient G A q → IsGeometricChevalleyQuotient G B r →
        ∃! e : A ≅ B, q ≫ commHom e.hom = r) ∧
    ∀ δ ε : ℕ, HasAffineDimension G δ → HasAffineDimension G ε → δ = ε

/-- Scalar extension preserves the quotient and the relative dimension of
its kernel, hence each witness to the affine dimension. -/
def ChevalleyQuotientBaseChangeStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (G : CommGroupScheme (Spec (CommRingCat.of k))),
    (∀ (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme),
      IsGeometricChevalleyQuotient G A q →
        IsGeometricChevalleyQuotient ((CommGroupScheme.baseChange b).obj G)
          ((baseChange b).obj A) ((CommGroupScheme.baseChange b).map q) ∧
        ∀ δ : ℕ, SmoothOfRelativeDimension δ (CommGroupScheme.kernel q).X.hom →
          SmoothOfRelativeDimension δ
            (CommGroupScheme.kernel ((CommGroupScheme.baseChange b).map q)).X.hom) ∧
    ∀ δ : ℕ, HasAffineDimension G δ →
      HasAffineDimension ((CommGroupScheme.baseChange b).obj G) δ

/-- The two invariance properties used to define the affine dimension at a point. -/
def ChevalleyQuotientInvarianceStatement : Prop :=
  ChevalleyQuotientUniquenessStatement.{u} ∧ ChevalleyQuotientBaseChangeStatement.{u}

end Langlands.AbelianScheme
