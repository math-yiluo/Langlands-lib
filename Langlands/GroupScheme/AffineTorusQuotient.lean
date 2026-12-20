import Langlands.GroupScheme.AffinePoints
import Langlands.GroupScheme.SubgroupFunctor
import Langlands.GroupScheme.Torus.DiagonalizableFaithfullyFlat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # A smooth quotient detected on affine tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u

/-- An exact pair on affine tests with smooth kernel and a lift of a
faithfully flat diagonalizable cover gives a smooth surjection of group
schemes with the specified kernel on arbitrary scheme tests. -/
def AffineTorusQuotientStatement : Prop :=
  ∀ (R : CommRingCat.{u}) [Nontrivial R] (Q X : Type u) [AddCommGroup Q] [AddCommGroup X]
    (r : Q →+ X), Function.Injective r →
    ∀ (H G : GroupScheme (Spec R)) [IsAffine H.X.left] [IsAffine G.X.left] [Smooth H.X.hom]
      (i : H.affinePointFunctor ⟶ G.affinePointFunctor)
      (p : G.affinePointFunctor ⟶ Diagonalizable.functor R Q)
      (s : Diagonalizable.functor R X ⟶ G.affinePointFunctor),
    (∀ A, Function.Injective (i.app A)) →
    (∀ A b, p.app A b = 1 ↔ ∃ a, i.app A a = b) →
    s ≫ p = Diagonalizable.restrict R r →
    ∃ (j : H ⟶ G) (q : G ⟶ (Diagonalizable.groupScheme R Q).toGrp)
      (t : (Diagonalizable.groupScheme R X).toGrp ⟶ G),
      Mono j.hom.hom ∧ Smooth q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
      (∀ (T : Over (Spec R)) (g : T ⟶ G.X),
        g ≫ q.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range j).carrier T) ∧
      t ≫ q = Diagonalizable.restrictMap R r ∧
      (∀ A (a : H.affinePoints A), a ≫ j.hom.hom = i.app A a) ∧
      (∀ A (b : G.affinePoints A),
        Corepresented.affinePointsEquiv _ (Diagonalizable.grpCorepresentation R Q) A
          (b ≫ q.hom.hom) = p.app A b) ∧
      (∀ A (x : affinePoints (Diagonalizable.groupScheme R X).toGrp A),
        x ≫ t.hom.hom = s.app A
          (Corepresented.affinePointsEquiv _ (Diagonalizable.grpCorepresentation R X) A x))

end Langlands.GroupScheme
