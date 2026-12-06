import Langlands.Cohomology.ArtinComparison.EtaleCoefficientDiagram
import Langlands.Cohomology.TopologicalCohomologyPullbackLimits
import Langlands.Geometry.EtaleCoefficientDiagramStagePullback
import Langlands.Geometry.EtaleDerivedPullbackIdentityOnSheaves
import Mathlib.CategoryTheory.Functor.Currying

/-! # Classical pullback of étale stage systems -/

noncomputable section

universe v w wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.EtaleGeometricDiagram
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable {R : Type} [CommRing R] {J : Type v} [Category.{w} J]
  {I : Type} [SmallCategory I] (B : J ⥤ (Over (Spec (.of ℂ)))ᵒᵖ)

set_option hygiene false in
local notation "Bsch" => B ⋙ (Over.forget (Spec (.of ℂ))).op
set_option hygiene false in
local notation "P" => CategoryTheory.Prod.fst J I ⋙ B
set_option hygiene false in
local notation "Psch" => CategoryTheory.Prod.fst J I ⋙ (Bsch)
set_option hygiene false in
local notation "X(" j ")" => (B.obj j).unop

variable [hft : ∀ j : J, LocallyOfFiniteType (X(j)).hom]
  (D : CoefficientDiagram R Psch)

private instance locallyOfFiniteTypeAtStage (x : J × I) :
    LocallyOfFiniteType (((P).obj x).unop).hom := hft x.1

set_option hygiene false in
local notation "Pcl(" a ")" => (schemePointTopCatFunctor ℂ ℂ).map (B.map a).unop
set_option hygiene false in
local notation "α(" j ")" => inverseImage (X(j)) R
set_option hygiene false in
local notation "H(" j "," q ")" => ordinaryCohomology (complexPoints (X(j))) R q

/-- The ordinary sheaves obtained by analytifying all stages at one base vertex. -/
def classicalStageSystem (j : J) : I ⥤ ModuleSheaf (complexPoints (X(j))) R :=
  D.stageDiagram j ⋙ α(j)

/-- The analytified coefficient maps for a fixed base arrow are natural in the stage. -/
def classicalStagePullback {j k : J} (a : j ⟶ k) (ha : Etale (B.map a).unop.left) :
    classicalStageSystem B D j ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} R) Pcl(a) ⟶
      classicalStageSystem B D k := by
  letI : Etale (B.map a).unop.left := ha
  let S := D.stageDiagram j
  let F := diagramInverseImage R Bsch a
  let P' := TopCat.Sheaf.pullback (ModuleCat.{0} R) Pcl(a)
  let e := classicalEtalePullbackIso (B.map a).unop R
  exact (Functor.associator S α(j) P').hom ≫ Functor.whiskerLeft S e.hom ≫
    (Functor.associator S F α(k)).inv ≫ Functor.whiskerRight (D.stagePullback a) α(k)

/-- The ordinary pullback for the stage system is the horizontal cohomology
arrow of the whole analytified coefficient diagram. -/
theorem classicalStagePullback_cohomology_app (q : ℕ) {j k : J} (a : j ⟶ k)
    (ha : Etale (B.map a).unop.left) (s : I) :
    (cohomologyPullbackOfDiagram R Pcl(a) q (classicalStagePullback B D a ha)).app s =
      classicalCoefficientCohomologyMap P D q
        ((a, 𝟙 s) : (j, s) ⟶ (k, s)) ha := by
  change cohomologyPullbackMap R Pcl(a) q _ = _
  simp only [classicalCoefficientCohomologyMap, classicalStagePullback,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app]
  rfl

section Vertical

open Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedGlobalPullback

variable [HasDerivedCategory.{wR} (ModuleCat.{0} R)]
  [hs : ∀ j : J, HasDerivedCategory.{wS}
    (Langlands.Geometry.EtaleDerivedSections.ModuleSheaf (X(j)).left R)]

private instance hasDerivedCategoryAtVertex (j : J) :
    HasDerivedCategory.{wS} (Langlands.Geometry.EtaleDerivedSections.ModuleSheaf
      ((Bsch).obj j).unop R) := hs j

private instance hasDerivedCategoryAtStage (x : J × I) :
    HasDerivedCategory.{wS} (Langlands.Geometry.EtaleDerivedSections.ModuleSheaf
      ((Psch).obj x).unop R) := hs x.1

set_option hygiene false in
local notation "GeH(" j "," q ")" => Langlands.Geometry.EtaleDerivedSections.cohomology
  ((Bsch).obj j).unop R q

omit hft in
private theorem etaleStageMap_cohomology (q : ℕ) (j : J) {s t : I} (b : s ⟶ t) :
    (D.cohomology q).map ((𝟙 j, b) : (j, s) ⟶ (j, t)) =
      (GeH(j, q)).map (D.stageMap j b) := by
  let e := diagramInverseImageId R Bsch j
  let M := D.obj (j, s)
  let a : (j, s) ⟶ (j, t) := (𝟙 j, b)
  have ha : D.map a = e.hom.app M ≫ D.stageMap j b :=
    (Iso.hom_inv_id_app_assoc e M (D.map a)).symm
  rw [CoefficientDiagram.cohomology_map]
  change cohomologyPullbackWithCoefficients.{0, wS, wS, wR}
    ((Bsch).map (𝟙 j)).unop R q (D.map a) = _
  rw [ha, cohomologyPullbackWithCoefficients, Functor.map_comp, ← Category.assoc]
  have hunit (f : (X(j)).left ⟶ (X(j)).left) (hf : f = 𝟙 (X(j)).left) :
      (Langlands.Geometry.EtaleDerivedGlobalPullback.cohomologyPullback.{0, wS, wS, wR} f R q).app M ≫
        (GeH(j, q)).map ((inverseImageCongr R hf).hom.app M ≫
          (inverseImageId R (X(j)).left).hom.app M) = 𝟙 _
      := by
    subst f
    rw [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
    exact Langlands.Geometry.EtaleDerivedGlobalPullback.cohomologyPullback_id.{0, wS, wR}
      (X := (X(j)).left) R q M
  have h : (Langlands.Geometry.EtaleDerivedGlobalPullback.cohomologyPullback.{0, wS, wS, wR}
        ((Bsch).map (𝟙 j)).unop R q).app M ≫
      (GeH(j, q)).map (e.hom.app M) = 𝟙 _ :=
    hunit _ (congrArg Quiver.Hom.unop ((Bsch).map_id j))
  erw [h]
  exact Category.id_comp _

variable (het : ∀ {i j : J × I} (a : i ⟶ j), Etale (((P).map a).unop.left)) (q : ℕ)
  (hiso : ∀ x : J × I, IsIso ((cohomologyComparison (X(x.1)) R q).app (D.obj x)))

set_option hygiene false in
local notation "Coh" => classicalCoefficientCohomology (hs := fun x => hs x.1) P D het q hiso

/-- In the vertical direction the ordinary cohomology of the analytified
diagram is the cohomology functor applied to the fixed-space stage system. -/
def classicalStageCohomologyIso (j : J) :
    CategoryTheory.Prod.sectR j I ⋙ Coh ≅ classicalStageSystem B D j ⋙ H(j, q) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro s t b
    let a : (j, s) ⟶ (j, t) := (𝟙 j, b)
    change (Coh).map a ≫ 𝟙 _ = 𝟙 _ ≫ (H(j, q)).map ((α(j)).map (D.stageMap j b))
    rw [Category.comp_id, Category.id_comp]
    have h := classicalCoefficientCohomologyMap_comm (hs := fun x => hs x.1) P D q a (het a)
    rw [etaleStageMap_cohomology B D q j b] at h
    have hn := (cohomologyComparison (X(j)) R q).naturality (D.stageMap j b)
    have : IsIso ((cohomologyComparison (X(j)) R q).app (D.obj (j, s))) := hiso (j, s)
    exact (cancel_epi ((cohomologyComparison (X(j)) R q).app (D.obj (j, s)))).mp
      (h.symm.trans hn))

/-- In the horizontal direction the stagewise ordinary cohomology pullbacks
give the map of the curried analytified cohomology diagram. -/
theorem classicalStageCohomologyIso_map {j k : J} (a : j ⟶ k) (ha : Etale (B.map a).unop.left) :
    (Functor.curry.obj Coh).map a ≫ (classicalStageCohomologyIso B D het q hiso k).hom =
      (classicalStageCohomologyIso B D het q hiso j).hom ≫
        cohomologyPullbackOfDiagram R Pcl(a) q (classicalStagePullback B D a ha) := by
  apply NatTrans.ext
  funext s
  let e := cohomologyPullbackOfDiagram R Pcl(a) q (classicalStagePullback B D a ha)
  let x : (j, s) ⟶ (k, s) := (a, 𝟙 s)
  change classicalCoefficientCohomologyMap P D q x (het x) ≫ 𝟙 _ = 𝟙 _ ≫ e.app s
  rw [Category.comp_id, Category.id_comp]
  exact (classicalStagePullback_cohomology_app B D q a ha s).symm

end Vertical

end Langlands.Cohomology.ArtinComparison
