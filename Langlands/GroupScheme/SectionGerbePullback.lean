import Langlands.GroupScheme.SectionOrbitGerbeReduction

/-! # Restriction of frames over the section -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R T : Over S}
  (b : SchemeAction G Z) (ε : C ⟶ Z) (s : C ⟶ R) {X Y : Over C.left}

private theorem fibre_fst (x : T ⟶ Z) :
    (fibreInclusion b x).hom.hom.left ≫ pullback.fst G.X.hom T.hom =
      pullback.fst (stabilizerGroup b).X.hom x.left ≫ (stabGroup b).left := by
  change (((baseChange x.left).map (stabilizerHom b)).hom.hom.left ≫
    (Descent.pullbackComparison Z.hom x.left T.hom x.w G).hom.hom.hom.left) ≫ _ = _
  rw [Category.assoc, Descent.pullbackComparison_hom_fst, ← Category.assoc]
  exact (congrArg (· ≫ pullback.fst G.X.hom Z.hom) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (stabIncl_left_fst b)))

theorem sectionGroupInclusion_fst (c : T ⟶ C) :
    (sectionGroupInclusion b ε c).hom.hom.left ≫ pullback.fst G.X.hom T.hom =
      pullback.fst (fibreGroup b ε).X.hom c.left ≫
        pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left := by
  rw [sectionGroupInclusion, Grp.comp_hom_hom, Over.comp_left, Category.assoc, fibre_fst,
    Descent.pullbackComparison_hom_fst_assoc]

private theorem group_point (f : X ⟶ Y) {V : Over X.left}
    (h : V ⟶ ((baseChange X.hom).obj (fibreGroup b ε)).X) :
    baseChangePointsEquiv f.left _ V
      (h ≫ (groupComparison (fibreGroup b ε) f).inv.hom.hom) ≫
          (sectionGroupInclusion b ε (basePoint Y)).hom.hom =
      baseChangePointsEquiv f.left _ V
        ((h ≫ (sectionGroupInclusion b ε (basePoint X)).hom.hom) ≫
          (groupComparison G ((Over.map C.hom).map f)).inv.hom.hom) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, baseChangePointsEquiv_left, Category.assoc,
      groupComparison, sectionGroupInclusion_fst]
    have h₁ := Descent.pullbackComparison_inv_fst_assoc Y.hom f.left X.hom (Over.w f)
      (fibreGroup b ε) (pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left)
    have h₂ := Descent.pullbackComparison_inv_fst ((Over.map C.hom).obj Y).hom
      ((Over.map C.hom).map f).left ((Over.map C.hom).obj X).hom (Over.w ((Over.map C.hom).map f)) G
    apply congrArg (h.left ≫ ·)
    exact h₁.trans ((sectionGroupInclusion_fst b ε (basePoint X)).symm.trans
      (congrArg ((sectionGroupInclusion b ε (basePoint X)).hom.hom.left ≫ ·) h₂.symm))
  · exact (Over.w _).trans (Over.w _).symm

private theorem orbit_fst (c : T ⟶ C) (V : Over T.left) :
    (toUnit V ≫ orbitPoint s c).left ≫ pullback.fst R.hom T.hom =
      V.hom ≫ c.left ≫ s.left := by
  have h := point_orbitPoint s (𝟙 R) s c (Category.comp_id _) V
  rw [Category.comp_id] at h
  exact congrArg (fun a => a.left) h

private theorem point_reindex_smul {B : Scheme.{u}} (H : GroupScheme B) {U W : Over B}
    (f : U ⟶ W) (Q : Fiber H W) {V : Over U.left}
    (h : V ⟶ ((baseChange U.hom).obj H).X) (t : V ⟶ ((reindex H f).obj Q).X) :
    point f.left Q.X V (h • t) =
      baseChangePointsEquiv f.left _ V (h ≫ (groupComparison H f).inv.hom.hom) •
        point f.left Q.X V t := by
  rw [show h • t = _ from (Q.pullback f.left).changeGroup_smul (groupComparison H f) h t]
  exact Q.pullbackPointsEquiv_smul f.left V _ t

variable [ModObj G.X R]

theorem reindex_section_frame (f : X ⟶ Y)
    {Q : Fiber (fibreGroup b ε) Y} {A : QuotientObject.Fiber G R ((Over.map C.hom).obj Y)}
    {j : Q.X ⟶ A.P.X}
    (hj : IsFrameMap (sectionGroupInclusion b ε (basePoint Y)) (orbitPoint s (basePoint Y))
      Q A j) :
    IsFrameMap (sectionGroupInclusion b ε (basePoint X)) (orbitPoint s (basePoint X))
      ((reindex (fibreGroup b ε) f).obj Q)
      ((QuotientObject.reindex G R ((Over.map C.hom).map f)).obj A)
      ((Over.pullback f.left).map j) := by
  constructor
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have hj' : j.left ≫ A.a.hom.left ≫ pullback.fst R.hom ((Over.map C.hom).obj Y).hom =
          Q.X.hom ≫ Y.hom ≫ s.left := by
        rw [← Category.assoc, ← Over.comp_left, hj.frame, orbit_fst]
        rfl
      rw [Over.comp_left, Category.assoc, orbit_fst]
      dsimp only [QuotientObject.reindex]
      rw [QuotientObject.restrict_fst]
      have hp : ((Over.pullback f.left).map j).left ≫ projection G ((Over.map C.hom).map f) A.P =
          projection (fibreGroup b ε) f Q ≫ j.left := pullback.lift_fst _ _ _
      rw [reassoc_of% hp, hj']
      change pullback.fst Q.X.hom f.left ≫ Q.X.hom ≫ Y.hom ≫ s.left =
        pullback.snd Q.X.hom f.left ≫ X.hom ≫ s.left
      rw [pullback.condition_assoc, Over.w_assoc]
    · exact (Over.w _).trans (Over.w _).symm
  · intro V h t
    apply (point f.left A.P.X V).injective
    rw [point_map]
    have h₁ := point_reindex_smul (fibreGroup b ε) f Q h t
    have h₂ := point_reindex_smul G ((Over.map C.hom).map f) A.P
      (h ≫ (sectionGroupInclusion b ε (basePoint X)).hom.hom) (t ≫ (Over.pullback f.left).map j)
    refine Eq.trans ?_ h₂.symm
    rw [h₁, hj.equivariant, group_point]
    exact congrArg (_ • ·) (point_map f.left j t).symm

end Langlands.GroupScheme.ActionStabilizer
