import Langlands.AlgebraicGeometry.IndSchemePresentation.Reduction
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Projective truncations in a scheme reduction -/

universe u v
open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

/-- A scheme reduction of an ind-projective presentation is separated.
The reduced stages embed as projective closed subschemes and give the
prescribed families on all affine tests. -/
def ProjectiveReductionStatement : Prop :=
  ∀ {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (M : IndSchemePresentation (k := CommRingCat.of K) F), M.Projective →
    ∀ R : M.Reduction, IsSeparated R.X.hom ∧
      ∀ n : ℕ, ∃ (Z : Over (Spec (CommRingCat.of K))) (i : Z ⟶ M.X n) (j : Z ⟶ R.X),
        IsReduced Z.left ∧ IsProjectiveMorphism Z.hom ∧ IsClosedImmersion i.left ∧
        Surjective i.left ∧ IsClosedImmersion j.left ∧
        ∀ (A : CommAlgCat.{u} K) (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ Z),
          R.points A (x ≫ j) = M.points n A (x ≫ i)

end Langlands.IndSchemePresentation
