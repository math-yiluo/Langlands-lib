import Langlands.GroupScheme.Loop.ConjugateAction
import Langlands.GroupScheme.Loop.LocalRepresentativeProof
import Langlands.GroupScheme.Loop.GrassmannianInjectiveProof
import Langlands.GroupScheme.Loop.PicardExtension

/-! # Picard equivariance of the change of frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop
open FppfTorsor

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}

/-- An isomorphism of two actions in which both the acting group and
the space may change. -/
structure Picard.ActionIso {P Q : CommAlgCat.{u} k ⥤ CommGrpCat.{u+1}}
    {X Y : CommAlgCat.{u} k ⥤ Type (u+1)}
    (a : Picard.FunctorAction P X) (b : Picard.FunctorAction Q Y) where
  group : P ≅ Q
  space : X ≅ Y
  equivariant : ∀ (A : CommAlgCat.{u} k) (p : P.obj A) (x : X.obj A),
    space.hom.app A ((a.action A).smul p x) =
      (b.action A).smul (group.hom.app A p) (space.hom.app A x)

variable {J H G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  [IsCommMonObj J.X] [IsCommMonObj H.X]
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom]
  [Smooth J.X.hom] [Smooth H.X.hom]

local notation "P" => Picard.functorOfTwists twistedTorsorStatement

private theorem picardExtension_cancel (e : J ≅ H) :
    picardExtension twistedTorsorStatement e.hom ≫ picardExtension twistedTorsorStatement e.inv =
      𝟙 (P J) := by
  have he : mapGroupOfTwists twistedTorsorStatement e.hom ≫
      mapGroupOfTwists twistedTorsorStatement e.inv = 𝟙 (grassmannian J) := by
    rw [← mapGroupOfTwists_comp, e.hom_inv_id, mapGroupOfTwists_id]
  ext A p
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he A) p

/-- Isomorphism of the commutative group functors by change of structure group. -/
def Picard.extensionIso (e : J ≅ H) : P J ≅ P H where
  hom := picardExtension twistedTorsorStatement e.hom
  inv := picardExtension twistedTorsorStatement e.inv
  hom_inv_id := picardExtension_cancel e
  inv_hom_id := picardExtension_cancel e.symm

variable [IsAffineHom G.X.hom]
  {D E : SpringerDatum G} {C C' : Over (Spec (CommRingCat.of (PowerSeries k)))}
  {χ : D.V ⟶ C} {χ' : E.V ⟶ C'}
  [IsSeparated C.hom] [IsSeparated C'.hom] [IsSeparated D.V.hom] [IsSeparated E.V.hom]
  (F : D.CentralizerFamily J χ) (F' : E.CentralizerFamily H χ')

/-- A Picard class represented by a loop acts by translation on every
framed torsor, without having to trivialize that torsor. -/
theorem SpringerDatum.CentralizerFamily.smul_loop (j : puncturedSpec A ⟶ J.X)
    (z : D.fibre.toFunctor.obj A) :
    (((F.functorAction Set.univ).action A).smul (Quotient.mk _ (ofLoop J (A := A) j)) z).val =
      translate (G := G) (A := A) (j ≫ F.hom.hom.hom) z.val := by
  let x : Framed G A := z.val.out
  have hx : z.val = Quotient.mk _ x := (Quotient.out_eq _).symm
  refine (Picard.act_loop twistedTorsorStatement (SpringerDatum.stable F.hom_fixes
    F.hom_extends Set.univ A) j x z hx).trans ?_
  have h : (loopEquiv J A).symm j ≫ ((baseChange (discSpec A).hom).map F.hom).hom.hom =
      (loopEquiv G A).symm (j ≫ F.hom.hom.hom) := by
    apply (loopEquiv G A).injective
    rw [MulEquiv.apply_symm_apply]
    have h' := baseChangePointsEquiv_comp (discSpec A).hom F.hom
      (Over.mk (puncture A).left) ((loopEquiv J A).symm j)
    change (SpringerDatum.overIso (puncture A)).hom ≫
      baseChangePointsEquiv _ _ _ _ = _
    rw [h', ← Category.assoc]
    exact congrArg (· ≫ F.hom.hom.hom) ((loopEquiv J A).apply_symm_apply j)
  rw [h, hx]
  rfl

namespace Conjugates
variable {e : J ≅ H} {r : 𝟙_ _ ⟶ G.X} (c : Conjugates F.hom F'.hom e r)
  (hD : D.DetectedBy F.hom) (hE : E.DetectedBy F'.hom)

private theorem smul_ofLoop (j : puncturedSpec A ⟶ J.X) (z : D.fibre.toFunctor.obj A) :
    (fibreIso c F.hom_extends hD F'.hom_extends hE).hom.app A
      (((F.functorAction Set.univ).action A).smul (Quotient.mk _ (ofLoop J (A := A) j)) z) =
      ((F'.functorAction Set.univ).action A).smul
        ((Picard.extensionIso e).hom.app A (Quotient.mk _ (ofLoop J (A := A) j)))
        ((fibreIso c F.hom_extends hD F'.hom_extends hE).hom.app A z) := by
  have h : (Picard.extensionIso e).hom.app A (Quotient.mk _ (ofLoop J (A := A) j)) =
      Quotient.mk _ (ofLoop H (A := A) (j ≫ e.hom.hom.hom)) :=
    extendClass_ofLoop twistedTorsorStatement e.hom j
  rw [h]
  apply Subtype.ext
  change translate (sectionLoopAt r A)
    (((F.functorAction Set.univ).action A).smul (Quotient.mk _ (ofLoop J (A := A) j)) z).val = _
  rw [F.smul_loop, F'.smul_loop]
  change translate (sectionLoopAt r A) (translate (A := A) (G := G) (j ≫ F.hom.hom.hom) z.val) =
    translate (A := A) (G := G) ((j ≫ e.hom.hom.hom) ≫ F'.hom.hom.hom)
      (translate (sectionLoopAt r A) z.val)
  rw [← translate_mul, ← translate_mul, Category.assoc]
  exact congrArg (fun g => translate (A := A) (G := G) g z.val) (c j)

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- Equivariance of the fibre isomorphism for the Picard actions. -/
def actionIso : Picard.ActionIso (F.functorAction Set.univ) (F'.functorAction Set.univ) where
  group := Picard.extensionIso e
  space := fibreIso c F.hom_extends hD F'.hom_extends hE
  equivariant A p z := by
    obtain ⟨B, i, hi, j, hj⟩ := localRepresentative J (A := A) p
    change (P J).map i p = Quotient.mk _ (ofLoop J j) at hj
    have hinj : Function.Injective (E.fibre.toFunctor.map i) := by
      intro x y h
      exact Subtype.ext (grassmannianInjective G i hi.injective (congrArg Subtype.val h))
    apply hinj
    rw [← (fibreIso c F.hom_extends hD F'.hom_extends hE).hom.naturality_apply,
      (F.functorAction Set.univ).map_smul, (F'.functorAction Set.univ).map_smul,
      ← (Picard.extensionIso e).hom.naturality_apply,
      ← (fibreIso c F.hom_extends hD F'.hom_extends hE).hom.naturality_apply, hj]
    exact smul_ofLoop F F' c hD hE _ _

end Conjugates
end Langlands.GroupScheme.Loop
