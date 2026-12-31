import Langlands.Representation.CuspidalInduction.CoverGeometry
import Langlands.Representation.CuspidalInduction.ActualCutLaw
import Langlands.Representation.CuspidalInduction.RecutGrid

/-! The actual lifted geometry for every splitting of the strict
character filtration, including depth zero and non-coprime covers. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
open CuspidalInduction.Cover
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
open Langlands.GroupScheme.RealTorusSpace

theorem positive_paired (r : ℝ≥0) (v : TranslationSpace D.i) :
    SectionAt.Paired (fun x => strict h x r) (positive D.i v) := by
  intro a ha b hb
  let z := Classical.arbitrary D.Apartment
  have e (g : rationalPoints G) (hg : g ∈ positive D.i v) :
      ∀ᶠ t : ℝ in atTop, g ∈ (Z h).moyPrasadPlus (ray (P := D) z v t) r :=
    exhaust (Z h) z v r hg
  obtain ⟨t,ht,hs⟩ := ((e a ha).and (e b hb)).exists
  refine ⟨D.apartmentMap (ray (P := D) z v t),?_⟩
  simp only [chart]
  exact ⟨ht,hs⟩

theorem stable_strict (r : ℝ≥0) (g : rationalPoints G) (x : D.ReducedBuilding) :
    ∃ y, MovesGroup g (strict h x r) (strict h y r) :=
  ⟨g • x,conjugate h g x r⟩

theorem covered_flats (r s : ℝ≥0) (past : List ℝ≥0) :
    letI := h.metric
    Covered (geometry h) (r := r) s past := by
  let _ := h.metric
  intro c f hf
  obtain ⟨C,_,rfl⟩ := (show ∃ C : Frame D (0 :: s :: past),
    C.region = c ∧ C.model h s = f from hf)
  exact ⟨paired_move (positive_paired h r _) (stable_strict h r) (C.move _),
    paired_move (positive_paired h r _) (stable_strict h r) (C.move _)⟩

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ext : Extension q)
    {r : ℝ≥0} (j : SectionAt q (fun x => strict h x r))

def upstairs :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    Geometry E D.ReducedBuilding := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact liftedGeometry (geometry h) j
    ext (covered_flats h r) (along_inside h)

theorem initial_level (x : D.ReducedBuilding) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    (upstairs h ext j).K x r = (j.lift x).range := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  exact level_eq (geometry h).toDepth j x

theorem retains_upstairs :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    (upstairs h ext j).Retains := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro b l m sub
  have fin := retains h b l m sub
  refine ⟨fin.strata,fun y eq => ?_⟩
  have same := fin.offers y eq
  ext A
  constructor
  · rintro ⟨B,hB,lt⟩
    exact ⟨B,same.le hB,lt⟩
  rintro ⟨B,hB,lt⟩
  exact ⟨B,same.ge hB,lt⟩

end CuspidalInduction.RootMotion.Actual
