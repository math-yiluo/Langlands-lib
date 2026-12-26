import Langlands.Ngo.Support.PointCapEvaluation
import Langlands.Ngo.Support.StrictLocalCap
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalShift

/-! # The projection formula on a shifted class over a point -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Geometry.Perverse Langlands.Ngo.Counting

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures localCapShift

set_option maxHeartbeats 900000

/-- Project a shifted class on the left of the compact image, then take
the proper adjoint of its value on an ordinary class. -/
def ProperShiftedProjectionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (Y : Over (Spec (.of K))) [IsProper Y.hom],
    let C := Db ℓ (point K).left
    let U := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (toPoint Y)
    let L := boundedConstructibleLowerShriek ℓ (toPoint Y)
    let A := compactUnit ℓ Y
    ∀ (H : Db ℓ (point K).left) (V : Db ℓ Y.left) (b : U.obj H ⟶ V)
      (i m j : ℤ) (h : -m + -i = -j) (a : (𝟙_ (Db ℓ (point K).left)) ⟦-i⟧ ⟶ H)
      (y : cupGroup ℓ Y m),
      let P := (β_ H A).hom ≫ boundedConstructibleExceptionalProjectionMorphism ℓ (toPoint Y)
        (𝟙_ _) H ≫ L.map ((λ_ (U.obj H)).hom ≫ b)
      let u := (λ_ A).inv⟦-i⟧' ≫
        (((curriedTensor (Db ℓ (point K).left)).flip.obj A).commShiftIso (-i)).inv.app (𝟙_ _) ≫
          a ▷ A ≫ P
      let v := (shiftFunctorAdd' (Db ℓ Y.left) (-m) (-i) (-j) h).hom.app (𝟙_ _) ≫
        (cupShift ℓ Y m y) ⟦-i⟧' ≫ (cupSource ℓ Y i).inv ≫ U.map a ≫ b
      letI : IsProper (toPoint Y).left := by rw [toPoint_left]; infer_instance
      (shiftFunctorAdd' C (-m) (-i) (-j) h).hom.app (𝟙_ _) ≫
        (properCupClass ℓ Y m y) ⟦-i⟧' ≫ u =
      (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ (toPoint Y)).homEquiv _ _
        ((cupSource ℓ Y j).hom ≫ v)

end Langlands.Ngo.Support
