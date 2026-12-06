import Langlands.Geometry.EtaleInverseImageTrivialFactors
import Langlands.Geometry.EtaleCoefficientDiagramPullback

/-! # Stage systems and pullback in étale coefficient diagrams -/

noncomputable section

universe u v w v' w'

open CategoryTheory AlgebraicGeometry

namespace Langlands.Geometry.EtaleInverseImage

open EtaleDerivedSections

/-- Inverse image of a stage map is compatible with the identity
comparisons on both sides of the base-change square. -/
theorem squareInverseImageMap_id_comp_map {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (p : Y ⟶ X) (f : X ⟶ X) (g : Y ⟶ Y)
    (h : p ≫ f = g ≫ p) (hf : f = 𝟙 X) (hg : g = 𝟙 Y)
    {M N : ModuleSheaf X R} (b : M ⟶ N) :
    squareInverseImageMap R p p f g h M ≫
        (inverseImage p R).map ((inverseImageCongr R hf).hom.app M ≫
          (inverseImageId R X).hom.app M ≫ b) =
      (inverseImageCongr R hg).hom.app ((inverseImage p R).obj M) ≫
        (inverseImageId R Y).hom.app ((inverseImage p R).obj M) ≫
        (inverseImage p R).map b := by
  rw [← Category.assoc ((inverseImageCongr R hf).hom.app M),
    Functor.map_comp, ← Category.assoc, squareInverseImageMap_id, Category.assoc]

end Langlands.Geometry.EtaleInverseImage

namespace Langlands.Geometry.EtaleGeometricDiagram.CoefficientDiagram

open EtaleDerivedSections EtaleInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {R : Type u} [CommRing R] {J : Type v} [Category.{w} J]
  {I : Type v'} [Category.{w'} I] {B : J ⥤ Scheme.{u}ᵒᵖ}
  (D : CoefficientDiagram R (CategoryTheory.Prod.fst J I ⋙ B))

set_option hygiene false in
local notation "P" => CategoryTheory.Prod.fst J I ⋙ B

private theorem map_composite_eq {i j k : J × I} (a : i ⟶ j) (b : j ⟶ k) (c : i ⟶ k)
    (h : a ≫ b = c) :
    (inverseImageComp R ((P).map a).unop ((P).map b).unop).hom.app (D.obj i) ≫
        (inverseImageCongr R ((congrArg Quiver.Hom.unop ((P).map_comp a b)).symm.trans
          (congrArg (fun t => ((P).map t).unop) h))).hom.app (D.obj i) ≫ D.map c =
      (diagramInverseImage R P b).map (D.map a) ≫ D.map b := by
  subst c
  simpa only [diagramInverseImageComp, Iso.trans_hom, NatTrans.comp_app, Category.assoc] using
    D.map_comp a b

private theorem inverseImageComp_rightIdentity {X Y : Scheme.{u}} (f : Y ⟶ X)
    (g : Y ⟶ Y) (hg : g = 𝟙 Y) (hcomp : g ≫ f = f) (M : ModuleSheaf X R) :
    (inverseImageComp R f g).hom.app M ≫ (inverseImageCongr R hcomp).hom.app M =
      (inverseImageCongr R hg).hom.app ((inverseImage f R).obj M) ≫
        (inverseImageId R Y).hom.app ((inverseImage f R).obj M) := by
  subst g
  rw [inverseImageComp_id_source_app, Category.assoc]
  change _ ≫ (inverseImageCongr R hcomp).inv.app M ≫
      (inverseImageCongr R hcomp).hom.app M = _
  rw [Iso.inv_hom_id_app, inverseImageCongr_refl]
  exact Category.comp_id _

private theorem inverseImageComp_leftIdentity {X Y : Scheme.{u}} (f : Y ⟶ X)
    (g : X ⟶ X) (hg : g = 𝟙 X) (hcomp : f ≫ g = f) (M : ModuleSheaf X R) :
    (inverseImageComp R g f).hom.app M ≫ (inverseImageCongr R hcomp).hom.app M =
      (inverseImage f R).map ((inverseImageCongr R hg).hom.app M ≫
        (inverseImageId R X).hom.app M) := by
  subst g
  rw [inverseImageComp_id_target_app, Category.assoc]
  change _ ≫ (inverseImageCongr R hcomp).inv.app M ≫
      (inverseImageCongr R hcomp).hom.app M = _
  rw [Iso.inv_hom_id_app, inverseImageCongr_refl]
  exact Category.comp_id _

/-- A stage map on a fixed scheme, using the inverse-image identity comparison. -/
def stageMap (j : J) {s t : I} (b : s ⟶ t) : D.obj (j, s) ⟶ D.obj (j, t) :=
  (diagramInverseImageId R B j).inv.app (D.obj (j, s)) ≫
    D.map ((𝟙 j, b) : (j, s) ⟶ (j, t))

/-- At a fixed stage, transport along an arrow of the base diagram. -/
abbrev horizontalMap {j k : J} (a : j ⟶ k) (s : I) :
    (diagramInverseImage R B a).obj (D.obj (j, s)) ⟶ D.obj (k, s) :=
  D.map ((a, 𝟙 s) : (j, s) ⟶ (k, s))

theorem horizontalMap_stageMap {j k : J} (a : j ⟶ k) {s t : I} (b : s ⟶ t) :
    D.horizontalMap a s ≫ D.stageMap k b =
      (diagramInverseImage R B a).map (D.stageMap j b) ≫ D.horizontalMap a t := by
  have hr := D.map_composite_eq ((a, 𝟙 s) : (j, s) ⟶ (k, s))
    ((𝟙 k, b) : (k, s) ⟶ (k, t)) ((a, b) : (j, s) ⟶ (k, t))
    (by ext <;> simp)
  have hl := D.map_composite_eq ((𝟙 j, b) : (j, s) ⟶ (j, t))
    ((a, 𝟙 t) : (j, t) ⟶ (k, t)) ((a, b) : (j, s) ⟶ (k, t))
    (by ext <;> simp)
  let M := D.obj (j, s)
  let f := (B.map a).unop
  have hrid : (B.map (𝟙 k)).unop = 𝟙 (B.obj k).unop :=
    congrArg Quiver.Hom.unop (B.map_id k)
  have hlid : (B.map (𝟙 j)).unop = 𝟙 (B.obj j).unop :=
    congrArg Quiver.Hom.unop (B.map_id j)
  change (inverseImageComp R f (B.map (𝟙 k)).unop).hom.app M ≫
    (inverseImageCongr R (show (B.map (𝟙 k)).unop ≫ f = f by rw [hrid, Category.id_comp])).hom.app M ≫
      D.map ((a, b) : (j, s) ⟶ (k, t)) = _ at hr
  change (inverseImageComp R (B.map (𝟙 j)).unop f).hom.app M ≫
    (inverseImageCongr R (show f ≫ (B.map (𝟙 j)).unop = f by rw [hlid, Category.comp_id])).hom.app M ≫
      D.map ((a, b) : (j, s) ⟶ (k, t)) = _ at hl
  rw [← Category.assoc, inverseImageComp_rightIdentity (hg := hrid)] at hr
  rw [← Category.assoc, inverseImageComp_leftIdentity (hg := hlid)] at hl
  let e := diagramInverseImageId R B k
  let d := diagramInverseImageId R B j
  let F := diagramInverseImage R B a
  change e.hom.app (F.obj M) ≫ D.map ((a, b) : (j, s) ⟶ (k, t)) =
    (diagramInverseImage R B (𝟙 k)).map (D.horizontalMap a s) ≫
      D.map ((𝟙 k, b) : (k, s) ⟶ (k, t)) at hr
  have hr' : e.hom.app (F.obj M) ≫ D.map ((a, b) : (j, s) ⟶ (k, t)) =
      e.hom.app (F.obj M) ≫ D.horizontalMap a s ≫ D.stageMap k b := by
    rw [hr]
    refine Eq.trans ?_ (e.hom.naturality_assoc (D.horizontalMap a s) (D.stageMap k b))
    change (diagramInverseImage R B (𝟙 k)).map (D.horizontalMap a s) ≫ _ =
      (diagramInverseImage R B (𝟙 k)).map (D.horizontalMap a s) ≫
        e.hom.app _ ≫ e.inv.app _ ≫ D.map ((𝟙 k, b) : (k, s) ⟶ (k, t))
    rw [Iso.hom_inv_id_app_assoc]
  change F.map (d.hom.app M) ≫ D.map ((a, b) : (j, s) ⟶ (k, t)) =
    F.map (D.map ((𝟙 j, b) : (j, s) ⟶ (j, t))) ≫ D.horizontalMap a t at hl
  have he := (cancel_epi (e.hom.app (F.obj M))).mp hr'
  have hd := congrArg (F.map (d.inv.app M) ≫ ·) hl
  rw [← Category.assoc, ← F.map_comp, Iso.inv_hom_id_app, F.map_id, Category.id_comp,
    ← Category.assoc, ← F.map_comp] at hd
  exact he.symm.trans hd

private theorem stageMap_comp (j : J) {s t z : I} (b : s ⟶ t) (c : t ⟶ z) :
    D.stageMap j (b ≫ c) = D.stageMap j (s := s) (t := t) b ≫ D.stageMap j (s := t) (t := z) c := by
  have h := D.map_composite_eq ((𝟙 j, b) : (j, s) ⟶ (j, t))
    ((𝟙 j, c) : (j, t) ⟶ (j, z)) ((𝟙 j, b ≫ c) : (j, s) ⟶ (j, z))
    (by ext <;> simp)
  let M := D.obj (j, s)
  let f := (B.map (𝟙 j)).unop
  let F := diagramInverseImage R B (𝟙 j)
  let e := diagramInverseImageId R B j
  have hid : f = 𝟙 (B.obj j).unop := congrArg Quiver.Hom.unop (B.map_id j)
  change (inverseImageComp R f f).hom.app M ≫
    (inverseImageCongr R ((congrArg (· ≫ f) hid).trans (Category.id_comp f))).hom.app M ≫
    D.map ((𝟙 j, b ≫ c) : (j, s) ⟶ (j, z)) = _ at h
  rw [← Category.assoc, inverseImageComp_leftIdentity (hg := hid)] at h
  change F.map (e.hom.app M) ≫ D.map ((𝟙 j, b ≫ c) : (j, s) ⟶ (j, z)) =
    F.map (D.map ((𝟙 j, b) : (j, s) ⟶ (j, t))) ≫
      D.map ((𝟙 j, c) : (j, t) ⟶ (j, z)) at h
  have hc := congrArg (F.map (e.inv.app M) ≫ ·) h
  rw [← Category.assoc, ← F.map_comp, Iso.inv_hom_id_app, F.map_id, Category.id_comp,
    ← Category.assoc, ← F.map_comp] at hc
  change D.map ((𝟙 j, b ≫ c) : (j, s) ⟶ (j, z)) =
    F.map (D.stageMap j b) ≫ D.map ((𝟙 j, c) : (j, t) ⟶ (j, z)) at hc
  have hn := e.hom.naturality_assoc (D.stageMap j b) (D.stageMap j c)
  change (F.map (D.stageMap j b) ≫
      e.hom.app (D.obj (j, t)) ≫ e.inv.app (D.obj (j, t)) ≫
        D.map ((𝟙 j, c) : (j, t) ⟶ (j, z))) =
      e.hom.app M ≫ D.stageMap j b ≫ D.stageMap j c at hn
  rw [Iso.hom_inv_id_app_assoc, ← hc] at hn
  change e.inv.app M ≫ D.map ((𝟙 j, b ≫ c) : (j, s) ⟶ (j, z)) = _
  rw [hn, Iso.inv_hom_id_app_assoc]

/-- The stage diagram on the scheme at a fixed base vertex. -/
def stageDiagram (j : J) : I ⥤ ModuleSheaf (B.obj j).unop R where
  obj s := D.obj (j, s)
  map b := D.stageMap j b
  map_id s := by
    change (diagramInverseImageId R B j).inv.app (D.obj (j, s)) ≫
      D.map (𝟙 (j, s)) = 𝟙 _
    rw [D.map_id]
    exact Iso.inv_hom_id_app (diagramInverseImageId R B j) (D.obj (j, s))
  map_comp := D.stageMap_comp j

/-- The horizontal coefficient maps are compatible with all stage transitions. -/
def stagePullback {j k : J} (a : j ⟶ k) :
    D.stageDiagram j ⋙ diagramInverseImage R B a ⟶ D.stageDiagram k where
  app s := D.horizontalMap a s
  naturality _ _ b := (D.horizontalMap_stageMap a b).symm

end Langlands.Geometry.EtaleGeometricDiagram.CoefficientDiagram
