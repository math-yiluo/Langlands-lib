import Langlands.GroupScheme.Torus.TranslationQuotient

/-! # Detecting bounds on invariant functions by orbit lifts -/

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.CommutativeAlgebra.StronglyGraded

namespace Langlands.GroupScheme.CharacterAction

/-- Invariant values belong to a subalgebra if the orbit value extends to
that subalgebra and there admits an fppf local lift. The fibre condition
only requires that equality of orbit values imply left translation. -/
def InvariantBoundStatement : Prop :=
  ∀ (R : CommRingCat.{u}) (G : GroupScheme (Spec R)) [IsAffine G.X.left]
    (M : Type u) [AddCommGroup M] (j : (Diagonalizable.groupScheme R M).toGrp ⟶ G),
    IsClosedSubgroup j → ∀ (Z : Over (Spec R)) (r : G.X ⟶ Z),
    (∀ (W : Over (Spec R)) (g h : W ⟶ G.X), g ≫ r = h ≫ r →
      h * g⁻¹ ∈ (SubgroupFunctor.range j).carrier W) →
    ∀ (A : CommAlgCat.{u} R) (B : Subalgebra R A)
      (x : (algSpec R).obj (op A) ⟶ G.X)
      (z : (algSpec R).obj (op (CommAlgCat.of R B)) ⟶ Z),
      x ≫ r = (algSpec R).map (CommAlgCat.ofHom B.val).op ≫ z →
      (∃ (U : Over (Spec R)) (p : U ⟶ (algSpec R).obj (op (CommAlgCat.of R B)))
        (u : U ⟶ G.X), Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
          u ≫ r = p ≫ z) →
      ∀ w ∈ degreeZero (c := (coaction (ofTranslation j)).hom.toRingHom),
        ((AffineCoordinates.pointEquiv G A).symm x).hom w ∈ B

end Langlands.GroupScheme.CharacterAction
