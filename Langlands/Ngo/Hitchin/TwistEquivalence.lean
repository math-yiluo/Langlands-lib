import Langlands.Ngo.Hitchin.PicardActionCoherence
import Langlands.GroupScheme.TorsorInverse

/-! # Translation and differences of twists on a Hitchin fibre -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {a : Parameter X C S} [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (h : HiggsPair.Invariant G χ)
  (R L : Picard X J a)

/-- The functor of twisting by one global centralizer torsor. -/
def twistBy : HiggsFiber X a χ h ⥤ HiggsFiber X a χ h :=
  (((Functor.const _).obj R).prod' (𝟭 _)) ⋙ picardAction E a h

variable {R L}

/-- Two successive twists cancel if their product has a section. -/
def cancelTwists (D : ContractedProduct R L) (s : 𝟙_ (Over (family X S).left) ⟶ D.Q.X) :
    𝟭 (HiggsFiber X a χ h) ≅ twistBy E h L ⋙ twistBy E h R := by
  refine NatIso.ofComponents (fun P => P.twistUnitIso E (I := D.Q) s ≪≫ P.twistAssocIso E D) ?_
  intro P Q v
  change v ≫ Q.twistUnit E s ≫ Q.twistAssoc E D =
    (P.twistUnit E s ≫ P.twistAssoc E D) ≫ twistMap E (𝟙 R) (twistMap E (𝟙 L) v)
  have f := twistAssoc_naturality E D D (𝟙 R) (𝟙 L) v
  rw [D.map_id] at f
  rw [Category.assoc, ← f, ← Category.assoc, ← twistUnit_naturality, Category.assoc]

variable (R L)

/-- A choice of product in the Picard groupoid of the parameter. -/
def productTorsor : ContractedProduct R L := by
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  exact (ContractedProduct.nonempty twistedTorsorStatement R L).some

variable [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

/-- Translation is an autoequivalence, with inverse translation by the inverse torsor. -/
def twistEquivalence : HiggsFiber X a χ h ≌ HiggsFiber X a χ h := by
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  let D := productTorsor R.inverse R
  let F := productTorsor R R.inverse
  let s : 𝟙_ (Over (family X S).left) ⟶ D.Q.X :=
    (1 : 𝟙_ (Over (family X S).left) ⟶ (centralizer X J a).X) ≫ (R.evaluation D).iso.inv
  exact CategoryTheory.Equivalence.mk (twistBy E h R) (twistBy E h R.inverse)
    (cancelTwists E h D s) (cancelTwists E h F (s ≫ (D.braiding F).iso.hom)).symm

variable {R L h}

/-- Move the target twist across an arrow. The resulting source twist is
by the product of the inverse target torsor with the source torsor. -/
def twistHomEquiv (D : ContractedProduct L.inverse R) (P Q : HiggsFiber X a χ h) :
    (P.twist E R ⟶ Q.twist E L) ≃ (P.twist E D.Q ⟶ Q) :=
  let e := twistEquivalence E h L
  (e.fullyFaithfulInverse.homEquiv (X := P.twist E R) (Y := Q.twist E L)).trans
    (Iso.homCongr (P.twistAssocIso E D).symm (e.unitIso.app Q).symm)

end Langlands.Ngo.Hitchin.HiggsFiber
