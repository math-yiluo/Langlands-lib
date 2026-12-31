import Langlands.Representation.CuspidalInduction.WalkGeometry

/-! An exit in each nonzero direction of each offered plane of
positive dimension. Assemble both stage laws on the actual grids. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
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

namespace Frame
variable {L : List ℝ≥0} (C : Frame D L)

theorem exit_along (hz : 0 ∈ L)
    {p : D.ReducedBuilding} (hp : p ∈ C.region)
    {d : TranslationSpace D.i} (hd : d ∈ C.plane.direction)
    {R : Set D.ReducedBuilding} (inv : ∀ g : rationalPoints G, ∀ t ∈ R, g • t ∈ R) :
    letI := h.metric
    CutSpace.rank (cuts D L) C.a = (strata h hz).dim R →
      ∃ B : (C.model h 0).Route p (C.subgroup (positive D.i d))
        (C.subgroup (positive D.i (-d))), B.Geometry (seg D) R := by
  let _ := h.metric
  intro rank
  have dir : d ∈ vectorSpan ℝ (facet (cuts D L) C.a) := by
    rw [← direction_affineSpan]
    exact hd
  obtain ⟨W⟩ := CutSpace.walk (cut_bounded h L) dir
  exact ⟨C.route h W hz hd hp,C.geometry_route h W hz hd hp inv rank⟩

end Frame

/-- A maximal cell of positive dimension in any invariant subset
gives a route for an actual proper geometric radical. -/
theorem exits (past : List ℝ≥0) {S : Set D.ReducedBuilding}
    (inv : ∀ g : rationalPoints G, ∀ t ∈ S, g • t ∈ S) :
    letI := h.metric
    let B := (geometry h).grid 0 past
    0 < B.A.dim S → B.C.Exits (B.A.top S) (seg D) S (Cover.radicals (ProperPair G)) := by
  let _ := h.metric
  let A₀ := ((geometry h).grid 0 past).A
  dsimp only
  intro pos c top p hp A ha
  obtain ⟨C,rc,mc⟩ := (show ∃ C : Frame D (0 :: 0 :: past), C.region = c ∧ C.model h 0 = A from ha)
  subst A
  have mem : C.chartAt C.a ∈ c := rc ▸ (cell_inside _ _ : C.chartAt C.a ∈ C.region)
  have high : grade D (0 :: 0 :: past) (C.chartAt C.a) = A₀.dim S :=
    (((geometry h).grid 0 past).A.at_top S top mem).2
  have rank : CutSpace.rank (cuts D (0 :: 0 :: past)) C.a = A₀.dim S :=
    (grade_chart h (L := 0 :: 0 :: past) (by simp) C.g C.a).symm.trans high
  have dim : 0 < Module.finrank ℝ C.plane.direction := by
    rw [Frame.plane,direction_affineSpan]
    exact pos.trans_eq rank.symm
  have nt := Module.finrank_pos_iff.mp dim
  obtain ⟨d,ne⟩ := exists_ne (0 : C.plane.direction)
  have non : d.val ≠ 0 := fun e => ne (Subtype.ext e)
  obtain ⟨B,ok⟩ := C.exit_along h (by simp) (show p ∈ C.region by rw [rc]; exact hp)
    d.property inv rank
  exact ⟨_,(C.move _).radical (proper_exit h.data non),_,B,ok⟩

universe uk
variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)]
    [TotallyDisconnectedSpace (rationalPoints G)]
    {κ : Type uk} [Field κ] {V : Type (max u uk)} [AddCommGroup V] [Module κ V]
    {π : Representation κ (rationalPoints G) V} {past : List ℝ≥0}

theorem stage_exits :
    letI := h.metric
    ∀ E : Stage (geometry h) π 0 past, 0 < E.dim →
      ((geometry h).grid 0 past).C.Exits E.top (seg D) (Function.support E.P)
        (Cover.radicals (ProperPair G)) := by
  let _ := h.metric
  intro E pos
  exact exits h past (S := Function.support E.P) (fun g _ ht => E.live_translate ht g) pos

end CuspidalInduction.RootMotion.Actual
