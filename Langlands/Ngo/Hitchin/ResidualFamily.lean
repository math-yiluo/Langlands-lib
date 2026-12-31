import Langlands.Ngo.Hitchin.InducedOrbit

/-! # Residual quotient families with a torsor of frames -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks.PointGeometry

namespace Langlands.Ngo.Hitchin.DiscProduct.ResidualProduct
open QuotientObject
open QuotientObject.Descent (base data value_pull output_left)
open TwistBaseChange (point_map point_smul)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {S : Scheme.{u}} (R : ResidualProduct S) {X Y : Over S}
attribute [local instance] TwistBaseChange.action glue_mul

/-- A change of frame with no local translation. -/
def includeFrames : R.frames ⟶ R.group :=
  Grp.homMk (lift (toUnit R.frames.X ≫ η[R.localGroup.X]) (𝟙 R.frames.X))

theorem includeFrames_act (m : X ⟶ R.frames.X) (y : X ⟶ R.localSpace) (z : X ⟶ R.framed.X) :
    R.action.act (m ≫ R.includeFrames.hom.hom) (lift y z) = lift y ((m ≫ R.marking) * z) := by
  change R.action.act (m ≫ lift (1 : R.frames.X ⟶ R.localGroup.X) (𝟙 _)) _ = _
  rw [comp_lift, MonObj.comp_one, Category.comp_id, act_lift, SchemeAction.act_one,
    MonObj.one_comp, div_one]

private def projection (X : Over S) (W : Over X.left) : (Over.map X.hom).obj W ⟶ X :=
  Over.homMk W.hom rfl

private lemma point_comp {W V : Over X.left} (Z : Over S) (p : W ⟶ V)
    (a : V ⟶ (Over.pullback X.hom).obj Z) :
    TwistBaseChange.point X.hom Z W (p ≫ a) =
      (Over.map X.hom).map p ≫ TwistBaseChange.point X.hom Z V a :=
  (Over.mapPullbackAdj X.hom).homEquiv_naturality_left_symm p a

variable [ModObj R.frames.X R.framed.X]
  (hm : ∀ {U : Over S} (m : U ⟶ R.frames.X) (z : U ⟶ R.framed.X),
    m • z = (m ≫ R.marking) * z)
  (y : X ⟶ R.localSpace) (A : Obj (QuotientObject.quotient R.frames R.framed.X) X)

private def pairMap : (data A).P.X ⟶ (Over.pullback X.hom).obj R.space :=
  (TwistBaseChange.point X.hom R.space _).symm (lift (projection X (data A).P.X ≫ y)
    (TwistBaseChange.point X.hom R.framed.X _ (data A).a.hom))

private theorem pairMap_apply {W : Over X.left} (p : W ⟶ (data A).P.X) :
    TwistBaseChange.point X.hom R.space W (p ≫ R.pairMap y A) =
      lift (projection X W ≫ y) (TwistBaseChange.point X.hom R.framed.X W (p ≫ (data A).a.hom)) := by
  have h : (Over.map X.hom).map p ≫ projection X (data A).P.X = projection X W :=
    Over.OverMorphism.ext (Over.w p)
  rw [point_comp, pairMap, Equiv.apply_symm_apply, comp_lift, ← Category.assoc, h, point_comp]

include hm in
private theorem pairMap_smul {W : Over X.left} (m : W ⟶ ((baseChange X.hom).obj R.frames).X)
    (p : W ⟶ (data A).P.X) :
    letI := R.action
    (m • p) ≫ R.pairMap y A =
      (m ≫ ((baseChange X.hom).map R.includeFrames).hom.hom) • (p ≫ R.pairMap y A) := by
  let := R.action
  apply (TwistBaseChange.point X.hom R.space W).injective
  rw [pairMap_apply, (data A).a.equivariant, point_smul X.hom R.frames,
    hm, point_smul X.hom R.group, pairMap_apply]
  have h : TwistBaseChange.point X.hom R.group.X W
      (m ≫ ((baseChange X.hom).map R.includeFrames).hom.hom) =
      TwistBaseChange.point X.hom R.frames.X W m ≫ R.includeFrames.hom.hom :=
    point_map X.hom R.includeFrames.hom.hom m
  rw [h]
  exact (R.includeFrames_act _ _ _).symm

variable [Flat R.group.X.hom] [LocallyOfFinitePresentation R.group.X.hom]
  [Flat R.frames.X.hom] [LocallyOfFinitePresentation R.frames.X.hom]
  [IsAffineHom R.frames.X.hom] [IsAffineHom R.group.X.hom]

include hm in
/-- Pair a local point with an unframed family. Every presentation of a
restriction by a frame induces the corresponding orbit presentation. -/
theorem exists_family : ∃ B : Obj R.quotient X, ∀ {Y : Over S} (f : Y ⟶ X)
    (z : Y ⟶ R.framed.X), Nonempty (pull f A ≅ orbitAt R.frames R.framed.X z) →
    Nonempty (pull f B ≅ R.point (f ≫ y) z) := by
  let := R.action
  have : IsAffineHom ((baseChange X.hom).obj R.frames).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom R.frames.X.hom›
  obtain ⟨B, hB⟩ := exists_inducedFamily R.group R.space (X := X)
    ((baseChange X.hom).map R.includeFrames) (data A).P (R.pairMap y A) (R.pairMap_smul hm y A)
  refine ⟨B, ?_⟩
  rintro Y f z ⟨e⟩
  let s := orbitAtHom R.frames R.framed.X z (pull f A) e.inv
  let v := ArrowDescent.proj f (base A) s.val
  have hz := congrArg Over.Hom.left s.property
  rw [output_left, value_pull, ← Category.assoc] at hz
  have hv : v.left ≫ Descent.value A = z.left :=
    (congrArg (· ≫ Descent.value A) (ArrowDescent.proj_left f (base A) s.val)).trans hz
  apply hB f v (lift (f ≫ y) z)
  let j : Y ⟶ (Over.map X.hom).obj (Over.mk f.left) := Over.homMk (𝟙 _) (by simp)
  have hj : j ≫ projection X (Over.mk f.left) = f := Over.OverMorphism.ext (Category.id_comp _)
  have h' : j ≫ TwistBaseChange.point X.hom R.framed.X _ (v ≫ (data A).a.hom) = z := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (v.left ≫ _) ≫ _ = _
    rw [Category.id_comp, Category.assoc]
    exact hv
  have h : j ≫ TwistBaseChange.point X.hom R.space _ (v ≫ R.pairMap y A) = lift (f ≫ y) z := by
    rw [pairMap_apply, comp_lift, ← Category.assoc, hj, h']
  have hh := congrArg Over.Hom.left h
  change 𝟙 _ ≫ (v.left ≫ _) ≫ _ = _ at hh
  rwa [Category.id_comp, Category.assoc] at hh

end Langlands.Ngo.Hitchin.DiscProduct.ResidualProduct
