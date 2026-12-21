import Langlands.AlgebraicGeometry.IndSchemePresentation.BoundedNeighborhoods

/-! # The reduction of a sequential ind-scheme -/

universe u v
open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

variable {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v}
    (P : IndSchemePresentation F)

/-- An affine test factors through the reduction of some stage, expressed
using a factorization through an arbitrary reduced scheme. -/
def InReduction (A : CommAlgCat.{u} k) (x : F.obj A) : Prop :=
  ∃ (n : ℕ) (Z : Over (Spec k)) (_ : IsReduced Z.left)
    (a : (algSpec k).obj (op A) ⟶ Z) (b : Z ⟶ P.X n), P.points n A (a ≫ b) = x

/-- A scheme representing the union of the reductions of the stages on
all affine tests, including tests with nilpotents. -/
structure Reduction where
  X : Over (Spec k)
  reduced : IsReduced X.left
  finiteType : LocallyOfFiniteType X.hom
  points (A : CommAlgCat.{u} k) : ((algSpec k).obj (op A) ⟶ X) → F.obj A
  injective (A : CommAlgCat.{u} k) : Function.Injective (points A)
  natural {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : (algSpec k).obj (op A) ⟶ X) :
    F.map f (points A x) = points B ((algSpec k).map f.op ≫ x)
  image (A : CommAlgCat.{u} k) (x : F.obj A) : x ∈ Set.range (points A) ↔ P.InReduction A x

/-- If each stage has a bounded open neighborhood in the final topology
on geometric points, the reduction is a scheme locally of finite type. -/
def ReductionStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F),
    P.FiniteType → P.HasBoundedNeighborhoods → Nonempty P.Reduction

end Langlands.IndSchemePresentation
