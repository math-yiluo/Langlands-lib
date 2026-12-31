import Langlands.Representation.CuspidalInduction.LiftStep
import Langlands.Representation.CuspidalInduction.LiftWalk
import Langlands.Representation.CuspidalInduction.LiftedCuts

/-! At depth zero a positive-dimensional top cell provides an exit
through a canonically lifted proper radical. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
open CuspidalInduction.Cover
attribute [local instance] affineSource pointTopology
universe uk
variable {κ : Type uk} [Field κ]
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional
open Langlands.GroupScheme.RealTorusSpace

universe v
variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E]
    {q : E →* rationalPoints G} (ext : Extension q)
    {r : ℝ≥0} (j : SectionAt q (fun x => strict h x r))
    {V : Type (max v uk)} [AddCommGroup V] [Module κ V] {π : Representation κ E V}
    {b s : ℝ≥0} {past : List ℝ≥0}

variable (contracts : ∀ P U, ProperPair G P U → Contracts P U)
include contracts

theorem lifted_exits :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ A : Stage (upstairs h ext j) π 0 past, 0 < A.dim →
      ((upstairs h ext j).grid 0 past).C.Exits A.top (seg D) (Function.support A.P)
        (canonicalRadicals (ProperPair G) q) := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A pos c top p hp R hr
  obtain ⟨C,rc,f⟩ := frame_of_offer h ext j R hr
  have mem : C.chartAt C.a ∈ c := rc ▸ (cell_inside _ _ : C.chartAt C.a ∈ C.region)
  have high : grade D (0 :: 0 :: past) (C.chartAt C.a) = A.dim :=
    (((upstairs h ext j).grid 0 past).A.at_top (Function.support A.P) top mem).2
  have rank : CutSpace.rank (cuts D (0 :: 0 :: past)) C.a = A.dim :=
    (grade_chart h (L := 0 :: 0 :: past) (by simp) C.g C.a).symm.trans high
  have dim : 0 < Module.finrank ℝ C.plane.direction := by
    rw [Frame.plane,direction_affineSpan]
    exact pos.trans_eq rank.symm
  have nt := Module.finrank_pos_iff.mp dim
  obtain ⟨d,ne⟩ := exists_ne (0 : C.plane.direction)
  have non : d.val ≠ 0 := fun e => ne (Subtype.ext e)
  have inv : ∀ g : rationalPoints G, ∀ t ∈ Function.support A.P, g • t ∈ Function.support A.P := by
    intro g t ht
    obtain ⟨e,rfl⟩ := ext.onto g
    exact A.live_translate ht e
  have dir : d.val ∈ vectorSpan ℝ (facet (cuts D (0 :: 0 :: past)) C.a) := by
    rw [← direction_affineSpan]
    exact d.property
  obtain ⟨W⟩ := CutSpace.walk (cut_bounded h _) dir
  obtain ⟨B,ok⟩ := C.lifted_walk h ext j W (by simp) d.property
    (show p ∈ C.region by rw [rc]; exact hp) inv rank R f
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨P,hp'⟩ := (C.move _).radical (proper_exit h.data non)
  have pairU := C.paired h r d.val
  exact ⟨_,⟨P,_,hp',j.onGroup pairU,
    j.over_equiv pairU (fun y => h.level.isOpen y r) (stable_strict h r)
      (contracts _ _ hp').1,j.over_range pairU⟩,_,B,ok⟩

theorem lifted_laws (k : Type uk) [Field k] :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    Laws k (upstairs h ext j) (canonicalRadicals (ProperPair G) q) := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  constructor
  · intro W _ _ ρ b' l A _ _ _
    exact lifted_step h ext j A
  intro W _ _ ρ l A _ pos
  exact lifted_exits h ext j contracts A pos

include ext in
theorem geometries (k : Type uk) [Field k] :
    letI := h.metric
    Geometries h.level (ProperPair G) k q (seg D) := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro i
  exact ⟨upstairs h ext i.2,rfl,rfl,lifted_laws h ext i.2 contracts k⟩

end CuspidalInduction.RootMotion.Actual
