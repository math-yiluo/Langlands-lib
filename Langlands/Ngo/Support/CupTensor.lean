import Langlands.Ngo.Support.CupScalar
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # External cup products and change of basis -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped TensorProduct

universe u v

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- The external cup product with proper first factor is a linear isomorphism.
Every finite basis on that factor gives unique right coefficients on the second. -/
def CupTensorStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X : Over (Spec (.of K))) [IsProper X.hom]
    (Y Z : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsSeparated Z.hom] (p : Z ⟶ X) (q : Z ⟶ Y),
    IsPullback p q (toPoint X) (toPoint Y) →
    ∀ [Algebra (PadicAlgCl ℓ) (cupRing ℓ X)] [Algebra (PadicAlgCl ℓ) (cupRing ℓ Y)]
      [Algebra (PadicAlgCl ℓ) (cupRing ℓ Z)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ X) = cupScalar ℓ X →
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ Y) = cupScalar ℓ Y →
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ Z) = cupScalar ℓ Z →
      (∃ e : (cupRing ℓ X ⊗[PadicAlgCl ℓ] cupRing ℓ Y) ≃ₗ[PadicAlgCl ℓ] cupRing ℓ Z,
        ∀ x y, e (x ⊗ₜ[PadicAlgCl ℓ] y) = cupPullback ℓ p x * cupPullback ℓ q y) ∧
      ∀ (I : Type v) [Fintype I] (b : Module.Basis I (PadicAlgCl ℓ) (cupRing ℓ X)),
        Function.Bijective (fun y : I → cupRing ℓ Y =>
          ∑ j, cupPullback ℓ p (b j) * cupPullback ℓ q (y j))

end Langlands.Ngo.Support
