import Langlands.GroupScheme.Loop.SpringerCentralizer
import Langlands.GroupScheme.Loop.PicardActionBaseChange
import Langlands.GroupScheme.Loop.PicardFunctor

/-! # Natural local Picard actions on Springer loci -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {k : CommRingCat.{u}}

/-- An action of a commutative group functor, compatible with coefficient maps. -/
structure Picard.FunctorAction (P : CommAlgCat.{u} k ⥤ CommGrpCat.{u+1})
    (X : CommAlgCat.{u} k ⥤ Type (u+1)) where
  action (A : CommAlgCat.{u} k) : MulAction (P.obj A) (X.obj A)
  map_smul {A B : CommAlgCat.{u} k} (f : A ⟶ B) (j : P.obj A) (x : X.obj A) :
    X.map f ((action A).smul j x) = (action B).smul (P.map f j) (X.map f x)

namespace SpringerDatum.CentralizerFamily

variable {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {D : SpringerDatum G}
  {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}
  (F : D.CentralizerFamily J χ)

/-- Evaluate the centralizer map at the reference section on the puncture. -/
def referenceLoop (A : CommAlgCat.{u} k) : (loop J).obj A →* (loop G).obj A where
  toFun j := loopEquiv G A ((loopEquiv J A).symm j ≫
    ((baseChange (discSpec A).hom).map F.hom).hom.hom)
  map_one' := by rw [map_one, MonObj.one_comp, map_one]
  map_mul' j l := by rw [map_mul, MonObj.mul_comp, map_mul]

variable [IsSeparated C.hom] [IsCommMonObj J.X]
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  [IsAffineHom G.X.hom] [IsSeparated D.V.hom]

/-- Twisting on an image locus, including its naturality in the test ring. -/
def functorAction (U : Set D.V.left) :
    Picard.FunctorAction (Picard.functorOfTwists twistedTorsorStatement J)
      (D.locus U).toFunctor where
  action := F.action U
  map_smul := Picard.map_act twistedTorsorStatement (D.locus U)
    (stable F.hom_fixes F.hom_extends U)

variable {A : CommAlgCat.{u} k}

/-- Evaluation using any representatives and any compatible twist. -/
theorem functorAction_val (U : Set D.V.left) (p : Framed J A) (x : Framed G A)
    (z : (D.locus U).toFunctor.obj A) (hz : z.val = Quotient.mk _ x)
    (a : Framed.IntegralAction F.hom x) (T : a.Twist p) :
    (((F.functorAction U).action A).smul (Quotient.mk _ p) z).val =
      Quotient.mk _ (a.twist p T) :=
  Picard.act_val twistedTorsorStatement (stable F.hom_fixes F.hom_extends U A) p x z hz a T

/-- On classes arising from loops the action is left multiplication by
the image in the centralizer of the reference section. -/
theorem functorAction_coset [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (U : Set D.V.left) (j : (loop J).obj A) (g : (loop G).obj A)
    (z : (D.locus U).toFunctor.obj A) (hz : z.val = ofCoset G A (QuotientGroup.mk g)) :
    (((F.functorAction U).action A).smul (ofCoset J A (QuotientGroup.mk j)) z).val =
      ofCoset G A (QuotientGroup.mk (F.referenceLoop A j * g)) := by
  refine (Picard.act_loop twistedTorsorStatement (stable F.hom_fixes F.hom_extends U A)
    j (ofLoop G g) z hz).trans ?_
  rw [ofCoset_mk]
  apply congrArg (Quotient.mk _)
  unfold ofLoop
  dsimp only [referenceLoop, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, MulEquiv.symm_apply_apply]
  rfl

/-- Equivariance of the regular inclusion for the twisting actions. -/
theorem regularInclusion_smul (p : Grassmannian J A) (z : D.regularPart.toFunctor.obj A) :
    D.regularInclusion.app A (((F.functorAction D.regular).action A).smul p z) =
      ((F.functorAction Set.univ).action A).smul p (D.regularInclusion.app A z) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    let x := z.val.out
    have hz : z.val = Quotient.mk _ x := (Quotient.out_eq _).symm
    obtain ⟨a, -⟩ := stable F.hom_fixes F.hom_extends D.regular A x (hz ▸ z.property)
    obtain ⟨T⟩ := a.exists_twist twistedTorsorStatement p
    apply Subtype.ext
    exact (F.functorAction_val D.regular p x z hz a T).trans
      (F.functorAction_val Set.univ p x (D.regularInclusion.app A z) hz a T).symm

end SpringerDatum.CentralizerFamily
end Langlands.GroupScheme.Loop
