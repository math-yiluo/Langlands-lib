import Langlands.Ngo.Hitchin.ResidualProduct
import Langlands.GroupScheme.TorsorActionGroupoid
import Langlands.AlgebraicGeometry.Stacks.PointRefinement

/-! # Objects and arrows of the residual quotient on test schemes -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks.PointGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.QuotientObject

open Descent (output output_left output_smul data base value_pull)
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} (G : GroupScheme S) [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] (Z : Over S) [ModObj G.X Z] {X Y : Over S}

private def fromSection (X Z : Over S) :
    (𝟙_ (Over X.left) ⟶ (Over.pullback X.hom).obj Z) ≃ (X ⟶ Z) :=
  (TwistBaseChange.point X.hom Z _).trans
    (Iso.homCongr (Over.isoMk (Iso.refl X.left) (by simp)) (Iso.refl Z))

omit [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private lemma fromSection_output (B : Obj (quotient G Z) X) (s : ArrowDescent.Sec (base B)) :
    fromSection X Z (s ≫ (data B).a.hom) = output B s := by
  apply Over.OverMorphism.ext
  rw [output_left]
  change 𝟙 _ ≫ (s.left ≫ (data B).a.hom.left) ≫ Limits.pullback.fst Z.hom X.hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, Category.assoc]

private instance flatPull (X : Over S) : Flat ((baseChange X.hom).obj G).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd G.X.hom X.hom))

private instance lfpPull (X : Over S) :
    LocallyOfFinitePresentation ((baseChange X.hom).obj G).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd G.X.hom X.hom))

/-- The orbit pair at a test point, in the actual fibre of the quotient. -/
def orbitAt (x : X ⟶ Z) : Obj (quotient G Z) X :=
  orbit ((baseChange X.hom).obj G) ((fromSection X Z).symm x)

/-- Arrows out of a trivialized pair are sections with prescribed image. -/
def orbitAtHom (x : X ⟶ Z) (B : Obj (quotient G Z) X) :
    (orbitAt G Z x ⟶ B) ≃ {s : ArrowDescent.Sec (base B) // output B s = x} := by
  refine (ULiftHom.equiv (C := Fiber G Z X)).symm.fullyFaithfulFunctor.homEquiv.trans ?_
  refine (orbitHomEquiv ((baseChange X.hom).obj G) ((fromSection X Z).symm x) (data B)).trans
    (Equiv.subtypeEquivRight fun s => ?_)
  rw [← fromSection_output, Equiv.eq_symm_apply]

private lemma orbitAt_value (x : X ⟶ Z) :
    output (orbitAt G Z x) (1 : 𝟙_ (Over X.left) ⟶ ((baseChange X.hom).obj G).X) = x := by
  rw [← fromSection_output]
  exact (congrArg (fromSection X Z) (orbit_unit ((baseChange X.hom).obj G)
    ((fromSection X Z).symm x))).trans ((fromSection X Z).apply_symm_apply x)

private def coefficients (y : X ⟶ Z) :
    (X ⟶ G.X) ≃ ArrowDescent.Sec (base (orbitAt G Z y)) :=
  (ArrowDescent.groupPt G (𝟙 X)).toEquiv

private lemma coefficients_output (y : X ⟶ Z) (k : X ⟶ G.X) :
    output (orbitAt G Z y) (coefficients G Z y k) = k • y := by
  have h := output_smul (orbitAt G Z y)
    (1 : 𝟙_ (Over X.left) ⟶ ((baseChange X.hom).obj G).X) k
  rw [orbitAt_value] at h
  refine Eq.trans (congrArg (output (orbitAt G Z y)) ?_) h
  exact (mul_one (ArrowDescent.groupPt G (𝟙 X) k)).symm

/-- A translator acts by right multiplication by its inverse on the left torsor. -/
def orbitAtArrows (x y : X ⟶ Z) :
    {k : X ⟶ G.X // k • x = y} ≃ (orbitAt G Z x ⟶ orbitAt G Z y) := by
  refine Equiv.trans ?_ (orbitAtHom G Z x (orbitAt G Z y)).symm
  refine Equiv.subtypeEquiv ((Equiv.inv _).trans (coefficients G Z y)) ?_
  intro k
  change k • x = y ↔ output (orbitAt G Z y) (coefficients G Z y k⁻¹) = x
  rw [coefficients_output, inv_smul_eq_iff, eq_comm]

private def pairIso {A B : Obj (quotient G Z) X} (f : A ⟶ B) : A ≅ B :=
  (ULiftHom.equiv (C := Fiber G Z X)).functor.mapIso
    ((Groupoid.isoEquivHom (data A) (data B)).symm (Descent.down f))

/-- Pulling back an orbit object gives the orbit object of the composite. -/
def pullOrbitAt (a : Y ⟶ X) (x : X ⟶ Z) :
    pull a (orbitAt G Z x) ≅ orbitAt G Z (a ≫ x) := by
  let B := orbitAt G Z x
  let e : ArrowDescent.Sec (base B) := (1 : 𝟙_ (Over X.left) ⟶ ((baseChange X.hom).obj G).X)
  let s : ArrowDescent.Pt (base B) a := toUnit (Over.mk a.left) ≫ e
  refine (pairIso G Z ((orbitAtHom G Z (a ≫ x) (pull a B)).symm
    ⟨(ArrowDescent.proj a (base B)).symm s, ?_⟩)).symm
  apply Over.OverMorphism.ext
  rw [output_left, value_pull, ← Category.assoc, ArrowDescent.lift_left]
  have h : e.left ≫ Descent.value B = x.left :=
    (output_left B e).symm.trans (congrArg Over.Hom.left (orbitAt_value G Z x))
  change (a.left ≫ e.left) ≫ _ = a.left ≫ x.left
  rw [Category.assoc, h]

/-- Orbit objects cover the entire geometric fibre. -/
theorem orbitAt_cover {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (B : Obj (quotient G Z) (Over.mk t)) :
    ∃ x : Over.mk t ⟶ Z, Nonempty (orbitAt G Z x ≅ B) := by
  obtain ⟨s⟩ := geometric_section (data B).P
  exact ⟨output B s, ⟨pairIso G Z ((orbitAtHom G Z _ B).symm ⟨s, rfl⟩)⟩⟩

end Langlands.GroupScheme.FppfTorsor.QuotientObject

namespace Langlands.Ngo.Hitchin.DiscProduct.ResidualProduct

open QuotientObject (orbitAt orbitAtArrows pullOrbitAt orbitAt_cover)

variable {S : Scheme.{u}} (R : ResidualProduct S) [Flat R.group.X.hom]
  [LocallyOfFinitePresentation R.group.X.hom] {T U : Over S}

/-- The residual quotient object of a local point and a framed class. -/
def point (y : T ⟶ R.localSpace) (z : T ⟶ R.framed.X) : Obj R.quotient T :=
  letI := R.action
  orbitAt R.group R.space (lift y z)

/-- Both residual equations together classify all arrows between these objects. -/
def pointArrows (y y' : T ⟶ R.localSpace) (z z' : T ⟶ R.framed.X) :
    R.Labels y y' z z' ≃ (R.point y z ⟶ R.point y' z') := by
  let := R.action
  exact (R.labelsEquiv y y' z z').trans (orbitAtArrows R.group R.space (lift y z) (lift y' z'))

/-- Compatibility with a change of test scheme. -/
def pullPoint (a : U ⟶ T) (y : T ⟶ R.localSpace) (z : T ⟶ R.framed.X) :
    pull a (R.point y z) ≅ R.point (a ≫ y) (a ≫ z) := by
  let := R.action
  refine pullOrbitAt R.group R.space a (lift y z) ≪≫ ?_
  rw [comp_lift]
  exact Iso.refl _

/-- Every geometric object is isomorphic to the image of a pair. -/
theorem point_cover {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (B : Obj R.quotient (Over.mk t)) :
    ∃ (y : Over.mk t ⟶ R.localSpace) (z : Over.mk t ⟶ R.framed.X),
      Nonempty (R.point y z ≅ B) := by
  let := R.action
  obtain ⟨x, e⟩ := orbitAt_cover R.group R.space t B
  refine ⟨x ≫ fst _ _, x ≫ snd _ _, ?_⟩
  change Nonempty (orbitAt R.group R.space (lift _ _) ≅ B)
  simpa using e

end Langlands.Ngo.Hitchin.DiscProduct.ResidualProduct
