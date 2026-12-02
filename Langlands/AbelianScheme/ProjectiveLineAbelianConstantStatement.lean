import Langlands.AbelianScheme.Basic
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Line

/-! # Morphisms from the projective line to an abelian variety are constant -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- **Morphisms from the projective line to an abelian variety are constant.** Let `K` be a
field and `B` an abelian scheme over `Spec K`. Every morphism `f : ℙ¹_K ⟶ B` of `K`-schemes
factors through the structure morphism `ℙ¹_K ⟶ Spec K`, that is, `f` is the constant map with
value a `K`-point `z` of `B`. -/
def ProjectiveLineAbelianConstantStatement : Prop :=
  ∀ (K : Type u) [Field K] (B : AbelianScheme (Spec (.of K)))
    (f : ProjectiveLine (Spec (.of K)) ⟶ B.X.left),
    f ≫ B.X.hom = ProjectiveLine (Spec (.of K)) ↘ Spec (.of K) →
    ∃ z : Spec (.of K) ⟶ B.X.left, f = ProjectiveLine (Spec (.of K)) ↘ Spec (.of K) ≫ z

end Langlands.AbelianScheme
