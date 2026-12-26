import Langlands.Ngo.Support.ProperCupIntegral
import Langlands.Ngo.Support.RelativeKunneth

/-! # A Tate class times a class from the second factor -/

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

set_option maxHeartbeats 900000

/-- Proper adjunction on the external product of a class in the Tate source
and an ordinary class. No trace is applied to the product. -/
def ProperExternalClassStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (X Y Z : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
    [IsProper Z.hom] (p : Z ⟶ X) (q : Z ⟶ Y) [IsProper q.left]
    (sq : IsPullback p q (toPoint X) (toPoint Y)) (d : ℕ),
    let U := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (toPoint Y)
    let V := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p
    let T := boundedConstructibleTateTwist ℓ Z d (2 * d)
    ∀ (r : V.obj (boundedConstructibleTateTwist ℓ X d (2 * d)) ≅ T)
      (t : CupTateIso ℓ X d (2 * d)) (i k m : ℤ) (h : 2 * (d : ℤ) + i = k)
      (x : cupGroup ℓ X k) (y : cupGroup ℓ Y m),
      let z := ShiftedHom.comp (cupMap ℓ m q y) (cupMap ℓ k p x) rfl
      let s := pullTraceShift (Functor.Monoidal.εIso V).symm r t
      let b := traceCupClass ℓ Z d s (m := i + m) (k := k + m) (by omega) z
      let a := traceCupClass ℓ X d t h x
      let w := (shiftFunctorAdd' (Db ℓ Y.left) (-m) (-i) (-(i + m)) (by omega)).hom.app (𝟙_ _) ≫
        (cupShift ℓ Y m y) ⟦-i⟧' ≫ (cupSource ℓ Y i).inv ≫ U.map a ≫ relativeHomologyMap ℓ sq d r
      letI : IsProper (toPoint Y).left := by rw [toPoint_left]; infer_instance
      b ≫ (boundedConstructibleLowerShriekCompToPoint ℓ q).inv.app T =
        (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ (toPoint Y)).homEquiv _ _
          ((cupSource ℓ Y (i + m)).hom ≫ w)

end Langlands.Ngo.Support
