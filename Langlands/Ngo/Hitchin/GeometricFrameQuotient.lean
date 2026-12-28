import Langlands.Ngo.Hitchin.FrameActionChart
import Langlands.GroupScheme.TorsorActionGroupoid

/-! # Geometric fibres of the quotient by change of frame -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.ArrowDescent

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

private def actionEquiv {G H Y Z : Type u} [Group G] [Group H]
    [MulAction G Y] [MulAction H Z] (i : G ≃* H) (j : Y ≃ Z)
    (h : ∀ g y, j (g • y) = i g • j y) : ActionCategory G Y ≌ ActionCategory H Z := by
  let F : ActionCategory G Y ⥤ ActionCategory H Z :=
    { obj a := j a.back
      map {a b} f := Functor.Elements.homMk (i f.hom) (by
        change i f.hom • j a.back = j b.back
        exact (h f.hom a.back).symm.trans (congrArg j f.map_val))
      map_id _ := Functor.Elements.hom_ext (map_one i)
      map_comp f g := Functor.Elements.hom_ext (map_mul i g.hom f.hom) }
  have : F.Faithful := ⟨fun {_ _} _ _ he => Functor.Elements.hom_ext (i.injective
    (congrArg (fun f => f.hom) he))⟩
  have : F.Full := by
    constructor
    intro a b f
    have hf : (show H from f.hom) • j a.back = j b.back := f.map_val
    have he : i.symm f.hom • a.back = b.back := j.injective (by
      rw [h, i.apply_symm_apply, hf])
    exact ⟨Functor.Elements.homMk (i.symm f.hom) he,
      Functor.Elements.hom_ext (i.apply_symm_apply _)⟩
  have : F.EssSurj := by
    constructor
    intro z
    refine ⟨(j.symm z.back : ActionCategory G Y), ⟨eqToIso ?_⟩⟩
    exact (congrArg (fun w : Z => (w : ActionCategory H Z)) (j.apply_symm_apply z.back)).trans
      (ActionCategory.back_coe z)
  have : F.IsEquivalence := {}
  exact F.asEquivalence

section
variable {S T : Scheme.{u}} (b : T ⟶ S)

private def unitMapIso : Over.mk b ≅ (Over.map b).obj (𝟙_ (Over T)) :=
  Over.isoMk (Iso.refl T) (by change 𝟙 _ ≫ 𝟙 _ ≫ b = b; simp)

private def sections (Z : Over S) :
    (𝟙_ (Over T) ⟶ (Over.pullback b).obj Z) ≃ (Over.mk b ⟶ Z) :=
  (TwistBaseChange.point b Z _).trans (Iso.homCongr (unitMapIso b).symm (Iso.refl _))

open private precomp from Langlands.Ngo.Hitchin.MarkingPoints

private def sectionsEquiv (G : GroupScheme S) (Z : Over S) [ModObj G.X Z] :
    letI := TwistBaseChange.action b G Z
    QuotientObject.Sections ((baseChange b).obj G) ((Over.pullback b).obj Z) ≌
      ActionCategory (Over.mk b ⟶ G.X) (Over.mk b ⟶ Z) := by
  letI := TwistBaseChange.action b G Z
  let i := (baseChangePointsEquiv b G (𝟙_ _)).trans (precomp G (unitMapIso b))
  refine actionEquiv i (sections b Z) ?_
  intro g z
  change (unitMapIso b).hom ≫ TwistBaseChange.point b Z _ (g • z) ≫ 𝟙 _ =
    ((unitMapIso b).hom ≫ TwistBaseChange.point b G.X _ g) •
      ((unitMapIso b).hom ≫ TwistBaseChange.point b Z _ z ≫ 𝟙 _)
  rw [Category.comp_id, Category.comp_id, TwistBaseChange.point_smul b G Z, ModObj.comp_smul]

end

variable {k Ω K : Type u} [Field k] [Field Ω] [Field K] [IsAlgClosed K]
  {X : Over (Spec (.of k))} {C : Over X.left} {J : CommGroupScheme C.left}
  [Smooth J.X.hom] {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) (b : Spec (.of K) ⟶ Spec (.of Ω))

local notation "M" => markedGroup X J p x

/-- Over a geometric test the torsor of frames has a section. -/
theorem geometric_essSurj : (E.fromFrameAction (Over.mk b)).EssSurj := by
  constructor
  intro Q
  apply (E.mem_essImage_fromFrameAction Q).mpr
  let m := Framing.testMark X x (Over.mk b)
  obtain ⟨s⟩ := geometric_section ((tor Q).pullback m.hom)
  exact ⟨sections m.hom (tor Q).X s⟩

/-- The full action groupoid, including automorphisms, computes the geometric fibre. -/
def geometricFrameEquivalence :
    E.FrameAction (Over.mk b) ≌ (parameterStack X J p).obj (.mk (op (Over.mk b))) := by
  have := (E.fromFrameActionFullyFaithful (Over.mk b)).full
  have := (E.fromFrameActionFullyFaithful (Over.mk b)).faithful
  have := E.geometric_essSurj b
  have : (E.fromFrameAction (Over.mk b)).IsEquivalence := {}
  exact (E.fromFrameAction (Over.mk b)).asEquivalence

/-- Equivalence from the geometric fibre of the scheme-torsor quotient
by the actual change-of-frame action to the unframed Picard groupoid. -/
def geometricQuotientEquivalence :
    letI := E.framingAction
    CategoryTheory.Equivalence
      ((QuotientObject.quotient (M).toGrp E.group.X).obj (.mk (op (Over.mk b))))
      ((parameterStack X J p).obj (.mk (op (Over.mk b)))) := by
  letI := E.framingAction
  have : Smooth (M).X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) _ (mark X x) (centralizer_smooth X J p)
  have : Smooth (M).toGrp.X.hom := ‹Smooth (M).X.hom›
  exact (QuotientObject.geometricFiberEquivalence (M).toGrp E.group.X b).symm.trans
    ((sectionsEquiv b (M).toGrp E.group.X).trans (E.geometricFrameEquivalence b))

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
