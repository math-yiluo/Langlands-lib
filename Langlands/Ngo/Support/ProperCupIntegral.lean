import Langlands.Ngo.Support.PointCapEvaluation
import Langlands.Ngo.Support.FiberHomology
import Langlands.Ngo.Support.CupIntegral

/-! # Integration on the compact direct image over a point -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Regard a class of degree `2d + m` as a shifted unit morphism to the
Tate source by undoing the given trivialization, then use proper adjunction. -/
def traceCupClass (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (Z : Over (Spec (.of K)))
    [IsProper Z.hom] (d : ℕ) (t : CupTateIso ℓ Z d (2 * d))
    {m k : ℤ} (h : 2 * (d : ℤ) + m = k) (x : cupGroup ℓ Z k) :
    (𝟙_ (Db ℓ (point K).left)) ⟦-m⟧ ⟶ fiberHomologyComplex ℓ Z d := by
  letI : IsProper (toPoint Z).left := by rw [toPoint_left]; infer_instance
  let b := x ≫ (shiftFunctorAdd' (Db ℓ Z.left) _ _ _ h).hom.app (𝟙_ _) ≫ t.inv⟦m⟧'
  let a := (shiftEquiv' (Db ℓ Z.left) (-m) m (neg_add_cancel m)).toAdjunction
  exact (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ (toPoint Z)).homEquiv _ _
    ((cupSource ℓ Z m).hom ≫ (a.homEquiv _ _).symm b)

/-- A smooth proper integral between proper schemes, evaluated on a homogeneous
class, is the compact image of the trace on the corresponding Tate class. -/
def ProperCupIntegralStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (Y Z : Over (Spec (.of K))) [IsProper Y.hom] [IsProper Z.hom]
    (q : Z ⟶ Y) [IsProper q.left] (d : ℕ) [SmoothOfRelativeDimension d q.left]
    (t : CupTateIso ℓ Z d (2 * d)) (I : cupRing ℓ Z →+ cupRing ℓ Y),
    IsCupIntegral ℓ q d t I → ∀ (m k : ℤ) (h : 2 * (d : ℤ) + m = k) (x : cupGroup ℓ Z k),
    ∃ y : cupGroup ℓ Y m, I (ShiftedEnd.incl _ k x) = ShiftedEnd.incl _ m y ∧
      traceCupClass ℓ Z d t h x ≫ (boundedConstructibleLowerShriekCompToPoint ℓ q).inv.app
          (boundedConstructibleTateTwist ℓ Z d (2 * d)) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint Y)).map (smoothTrace ℓ q d) =
      properCupClass ℓ Y m y

end Langlands.Ngo.Support
