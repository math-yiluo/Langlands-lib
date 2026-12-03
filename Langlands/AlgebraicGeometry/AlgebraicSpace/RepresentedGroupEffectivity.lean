import Langlands.AlgebraicGeometry.AlgebraicSpace.FpqcRepresentedAtlasDescent
import Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentedGroupDescentData
import Langlands.GroupScheme.Descent.FpqcSchemeSolutionSections

/-! # Recovering the algebraic space from effective group scheme descent -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentedGroupDescent

open Langlands.GroupScheme
open Langlands.GroupScheme.Descent

variable {B S : Scheme.{u}} (p : S ⟶ B)
  {G : (Over B)ᵒᵖ ⥤ GrpCat.{u + 1}} {F : Presheaf B}
  (α : G ⋙ forget GrpCat.{u + 1} ≅ F) {P : Over S}
  (ρ : (schemeYoneda S).obj P ≅ (restrictPresheaf p).obj F)

private theorem representation_apply (U : Over S) (x : U ⟶ P) :
    α.hom.app (op ((Over.map p).obj U)) ((representation p α ρ).homEquiv x) =
      ρ.hom.app (op U) (ULift.up x) := by
  change α.hom.app _ (α.inv.app _ (ρ.hom.app _ (ULift.up x))) = _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app α.inv_hom_id _) _

variable {W : Over B} (a : (schemeYoneda B).obj W ⟶ F)

private abbrev atlasMap : (Over.pullback p).obj W ⟶ P :=
  (schemeYoneda S).preimage (restrictAtlas p a ≫ ρ.inv)

private theorem atlasMap_fac :
    (schemeYoneda S).map (atlasMap p ρ a) ≫ ρ.hom = restrictAtlas p a := by
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem pointComparison_atlasMap
    {T : Scheme.{u}} {q : T ⟶ S} {c : T ⟶ B} (hq : q ≫ p = c)
    (U : Over T) (x : (Over.map q).obj U ⟶ (Over.pullback p).obj W) :
    α.hom.app (op ((Over.map c).obj U)) (pointComparison p (representation p α ρ) hq U
      ((baseChangePointsEquiv q (groupScheme p (representation p α ρ)) U).symm
        (x ≫ atlasMap p ρ a))) =
      a.app (op ((Over.map c).obj U)) (ULift.up
        ((BaseChangeComparison.overIso p q c hq U).hom ≫
          ((Over.mapPullbackAdj p).homEquiv ((Over.map q).obj U) W).symm x)) := by
  let j := (BaseChangeComparison.overIso p q c hq U).hom
  rw [pointComparison_apply, MulEquiv.apply_symm_apply]
  change α.hom.app _ ((G ⋙ forget GrpCat.{u + 1}).map j.op
    ((representation p α ρ).homEquiv (x ≫ atlasMap p ρ a))) = _
  rw [NatTrans.naturality_apply α.hom j.op, representation_apply]
  have h :=
    types_congr_hom (NatTrans.congr_app (atlasMap_fac p ρ a) (op ((Over.map q).obj U)))
      (show ULift.{u + 1} ((Over.map q).obj U ⟶ (Over.pullback p).obj W) from ULift.up x)
  change ρ.hom.app _ (ULift.up (x ≫ atlasMap p ρ a)) = _ at h
  rw [h]
  change F.map j.op (a.app _ (ULift.up (((Over.mapPullbackAdj p).homEquiv
    ((Over.map q).obj U) W).symm x))) = _
  simp only [schemeYoneda_app_up, op_comp, F.map_comp_apply, j]

variable (sol : Solution (datum p (representation p α ρ)))

private theorem atlas_map_descends [Flat p] [Surjective p] [QuasiCompact p] :
    ∃ b : W ⟶ sol.obj.X,
      (Over.pullback p).map b ≫ sol.schemeSolution.iso.hom = atlasMap p ρ a := by
  let C := groupScheme p (representation p α ρ)
  let W' := (Over.pullback p).obj W
  let D := datum p (representation p α ρ)
  let w : W' ⟶ C.X := atlasMap p ρ a
  have hw : w ∈ SchemeSolution.sectionSubgroup (D := D) W := by
    intro Z x y hxy
    let z₁ := x ≫ W'.hom
    let z₂ := y ≫ W'.hom
    have h : z₁ ≫ p = z₂ ≫ p := by
      change (x ≫ pullback.snd W.hom p) ≫ p = (y ≫ pullback.snd W.hom p) ≫ p
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hxy, Category.assoc,
        pullback.condition, ← Category.assoc]
    let r : Z ⟶ Overlap p := pullback.lift z₁ z₂ h
    let T : Over (Overlap p) := Over.mk r
    let c := Descent.fst p ≫ p
    have h₁ : Descent.fst p ≫ p = c := rfl
    have h₂ : Descent.snd p ≫ p = c := pullback.condition.symm
    have hr₁ : r ≫ Descent.fst p = z₁ := pullback.lift_fst _ _ _
    have hr₂ : r ≫ Descent.snd p = z₂ := pullback.lift_snd _ _ _
    let x₁ : (Over.map (Descent.fst p)).obj T ⟶ W' := Over.homMk x hr₁.symm
    let y₂ : (Over.map (Descent.snd p)).obj T ⟶ W' := Over.homMk y hr₂.symm
    let xS : Over.mk z₁ ⟶ C.X := Over.homMk x rfl ≫ w
    let yS : Over.mk z₂ ⟶ C.X := Over.homMk y rfl ≫ w
    let i₁ := sectionPullbackEquivOfEq (Descent.fst p) r z₁ hr₁ C
    let i₂ := sectionPullbackEquivOfEq (Descent.snd p) r z₂ hr₂ C
    have hx : i₁ xS = (baseChangePointsEquiv (Descent.fst p) C T).symm (x₁ ≫ w) := by
      apply (baseChangePointsEquiv (Descent.fst p) C T).injective
      rw [MulEquiv.apply_symm_apply]
      apply Over.OverMorphism.ext
      simp only [i₁, baseChangePointsEquiv_left, sectionPullbackEquivOfEq_apply_left]
      exact pullback.lift_fst xS.left r _
    have hy : i₂ yS = (baseChangePointsEquiv (Descent.snd p) C T).symm (y₂ ≫ w) := by
      apply (baseChangePointsEquiv (Descent.snd p) C T).injective
      rw [MulEquiv.apply_symm_apply]
      apply Over.OverMorphism.ext
      simp only [i₂, baseChangePointsEquiv_left, sectionPullbackEquivOfEq_apply_left]
      exact pullback.lift_fst yS.left r _
    have hpoint : i₁ xS ≫ D.overlap.hom.hom.hom = i₂ yS := by
      apply (pointComparison p (representation p α ρ) h₂ T).injective
      change pointComparison p (representation p α ρ) h₂ T
        (i₁ xS ≫ (transitionIso p (representation p α ρ) h₁ h₂).hom.hom.hom) = _
      rw [pointComparison_transition, hx, hy]
      apply (ConcreteCategory.bijective_of_isIso (α.hom.app (op ((Over.map c).obj T)))).injective
      change α.hom.app _ (pointComparison p (representation p α ρ) h₁ T
        ((baseChangePointsEquiv (Descent.fst p) C T).symm (x₁ ≫ atlasMap p ρ a))) =
        α.hom.app _ (pointComparison p (representation p α ρ) h₂ T
          ((baseChangePointsEquiv (Descent.snd p) C T).symm (y₂ ≫ atlasMap p ρ a)))
      rw [pointComparison_atlasMap, pointComparison_atlasMap]
      congr 2
      apply Over.OverMorphism.ext
      change 𝟙 Z ≫ x ≫ pullback.fst W.hom p = 𝟙 Z ≫ y ≫ pullback.fst W.hom p
      simpa only [Category.id_comp] using hxy
    change D.sectionTransport z₁ z₂ h xS = yS
    change i₂.symm (i₁ xS ≫ D.overlap.hom.hom.hom) = yS
    rw [hpoint, MulEquiv.symm_apply_apply]
  let u : SchemeSolution.sectionSubgroup (D := D) W := ⟨w, hw⟩
  exact ⟨sol.schemeSolution.fpqcSectionDesc u, sol.schemeSolution.localSection_fpqcSectionDesc u⟩

/-- A solution of the represented group datum gives a scheme representation
of the original separated space. -/
theorem representableBy_of_solution [Flat p] [Surjective p] [QuasiCompact p]
    (X : AlgebraicSpace B) (hX : IsSeparated X)
    (α : G ⋙ forget GrpCat.{u + 1} ≅ X.presheaf)
    (ρ : (schemeYoneda S).obj P ≅ (restrictPresheaf p).obj X.presheaf)
    (sol : Solution (datum p (representation p α ρ))) :
    Nonempty (X.presheaf.RepresentableBy sol.obj.X) := by
  obtain ⟨V, a, ha, hs⟩ := X.property.2
  obtain ⟨b, hb⟩ := atlas_map_descends p α ρ a sol
  let e : (Over.pullback p).obj sol.obj.X ≅ P := sol.schemeSolution.iso
  refine representableBy_of_descendedAtlas p X.toSheaf hX a ha hs
    ((schemeYoneda S).mapIso e ≪≫ ρ) b ?_
  change (schemeYoneda S).map ((Over.pullback p).map b) ≫
    (schemeYoneda S).map e.hom ≫ ρ.hom = _
  rw [← Functor.map_comp_assoc, show (Over.pullback p).map b ≫ e.hom = atlasMap p ρ a from hb]
  exact atlasMap_fac p ρ a

end Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentedGroupDescent
