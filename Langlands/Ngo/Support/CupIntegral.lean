import Langlands.CategoryTheory.ShiftedIntegralBaseChange
import Langlands.Ngo.Support.CupTrace
import WeilConjectures.SmoothPurity.TraceBaseChange

/-! # Integration on a product via the smooth trace -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)]
  {X Y Z : Over (Spec (.of K))} [IsProper X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

local notation "U" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ

/-- Integration along a smooth proper morphism with a specified identification
of the Tate source. The map is characterized on all shifted presentations. -/
def IsCupIntegral (q : Z ⟶ Y) [IsProper q.left] (d : ℕ) [SmoothOfRelativeDimension d q.left]
    (t : CupTateIso ℓ Z d (2 * d)) (I : cupRing ℓ Z →+ cupRing ℓ Y) : Prop :=
  IsShiftedIntegral (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ q)
    (Functor.Monoidal.εIso (U q)).symm t (smoothTrace ℓ q d) I

/-- The compact exchange and the identification of the Tate sources
intertwine the smooth traces in a product square. -/
def IsCupTraceComparison (p : Z ⟶ X) (q : Z ⟶ Y)
    (sq : IsPullback p q (toPoint X) (toPoint Y)) (d : ℕ)
    [SmoothOfRelativeDimension d (toPoint X).left] [SmoothOfRelativeDimension d q.left]
    (r : (U p).obj (boundedConstructibleTateTwist ℓ X d (2 * d)) ≅
      boundedConstructibleTateTwist ℓ Z d (2 * d)) : Prop :=
  (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app
      (boundedConstructibleTateTwist ℓ X d (2 * d)) ≫
      (boundedConstructibleLowerShriek ℓ q).map r.hom ≫ smoothTrace ℓ q d =
    (U (toPoint Y)).map (smoothTrace ℓ (toPoint X) d) ≫
      (Functor.Monoidal.εIso (U (toPoint Y))).inv

/-- Fibre integration on a product. The trivialization on the product is
transported from the first factor by a trace-compatible comparison. -/
def CupIntegralStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X : Over (Spec (.of K))) [IsProper X.hom] (d : ℕ)
    [SmoothOfRelativeDimension d (toPoint X).left] (t : CupTateIso ℓ X d (2 * d))
    (Y Z : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ X) (q : Z ⟶ Y) [IsProper q.left] [SmoothOfRelativeDimension d q.left]
    (sq : IsPullback p q (toPoint X) (toPoint Y)),
    let V := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p
    ∃ r : V.obj (boundedConstructibleTateTwist ℓ X d (2 * d)) ≅
        boundedConstructibleTateTwist ℓ Z d (2 * d),
      IsCupTraceComparison ℓ p q sq d r ∧
      ∃ I, IsCupIntegral ℓ q d (pullTraceShift (Functor.Monoidal.εIso V).symm r t) I ∧
        ∀ x y, I (cupPullback ℓ p x * cupPullback ℓ q y) = cupScalar ℓ Y (cupTrace ℓ X d t x) * y

end Langlands.Ngo.Support
