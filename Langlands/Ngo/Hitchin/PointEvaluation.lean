import Langlands.Ngo.Hitchin.Cameral
import Langlands.AlgebraicGeometry.Modules.LinearStructure
import Langlands.AlgebraicGeometry.Modules.Tensor
import Langlands.AlgebraicGeometry.LocallyFreeRank
import Langlands.AlgebraicGeometry.Picard.LineBundle
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Evaluation at a fixed point of the curve

Ngô, Lemma 4.7.2 and §5.3.1. For a constant mark, evaluation has target
the fibre of the coefficient scheme at that mark.
-/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

namespace Langlands.Ngo.Hitchin

/-- A common finite étale splitting cover for the locally free modules. -/
def EtaleSplit {Y : Scheme.{u}} {I : Type u} (E : I → Y.Modules) (r : I → ℕ) : Prop :=
  ∃ (U : Scheme.{u}) (p : U ⟶ Y), IsFinite p ∧ Etale p ∧ Surjective p ∧
    ∀ i, Nonempty ((Scheme.Modules.pullback p).obj (E i) ≅
      SheafOfModules.free (R := U.ringCatSheaf) (ULift.{u} (Fin (r i))))

/-- A linear coefficient scheme with positive weights whose untwisted
summands become free on one finite étale cover. -/
def HasSplitPresentation {Y : Scheme.{u}} (D : LineBundle Y) (C : Over Y) : Prop :=
  ∃ (I : Type u) (_ : Finite I) (E : I → Y.Modules) (r w : I → ℕ),
    (∀ i, IsLocallyFreeOfRank (E i) (r i)) ∧ (∀ i, 0 < w i) ∧ EtaleSplit E r ∧
    Nonempty (LinearStructure C (fun i => tensorObj (E i) (tensorPow D.obj (w i))))

variable {B : Scheme.{u}} (X : Over B) {S : Over B} {C : Over X.left}
  (x : B ⟶ X.left) (hx : x ≫ X.hom = 𝟙 B)

/-- The constant mark associated to the section `x`. -/
def constantMark (S : Over B) : S ⟶ X :=
  Over.homMk (S.hom ≫ x) (by rw [Category.assoc, hx, Category.comp_id])

/-- Evaluation of a family of sections in the fibre over `x`. -/
def pointEvaluation (a : Parameter X C S) : S.left ⟶ pullback C.hom x :=
  pullback.lift (mark X (constantMark X x hx S) ≫ a.left) S.hom (by
    rw [Category.assoc, Over.w a]
    exact pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
theorem pointEvaluation_fst (a : Parameter X C S) :
    pointEvaluation X x hx a ≫ pullback.fst C.hom x =
      mark X (constantMark X x hx S) ≫ a.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pointEvaluation_snd (a : Parameter X C S) :
    pointEvaluation X x hx a ≫ pullback.snd C.hom x = S.hom :=
  pullback.lift_snd _ _ _

end Langlands.Ngo.Hitchin
