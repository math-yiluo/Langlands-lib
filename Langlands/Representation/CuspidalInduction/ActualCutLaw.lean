import Langlands.Representation.CuspidalInduction.ActualExits
import Langlands.Representation.CuspidalInduction.Drop
import Langlands.Representation.CuspidalInduction.OrientedAxes
import Langlands.Representation.CuspidalInduction.JoinAxes
import Langlands.Representation.CuspidalInduction.ReindexFrame

/-! The actual cut step at every positive depth. The line witness
works at every parameter. The first-germ lemma then chooses a short one. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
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

variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)] [TotallyDisconnectedSpace (rationalPoints G)]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ (rationalPoints G) V}
     {b s : ℝ≥0} {past : List ℝ≥0}

theorem all_segments (hs : s < b) {x z : D.ReducedBuilding} (ne : x ≠ z)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := h.metric
    ∀ E : Stage (geometry h) π b past, Early h E s x z (line h x z t) := by
  let _ := h.metric
  intro E i j supp
  obtain ⟨C,rc,mc⟩ := (show ∃ C : Frame D (0 :: b :: past), C.region = i.val.1.val ∧
    C.model h b = i.val.2.val from i.val.2.property)
  obtain ⟨B,rb,mb⟩ := (show ∃ B : Frame D (0 :: b :: past), B.region = j.val.1.val ∧
    B.model h b = j.val.2.val from j.val.2.property)
  have cz : seg D (C.chartAt C.a) z ⊆ Function.support E.P :=
    closed_end h _ E j.property (supp _ (rc ▸ (cell_inside _ _ : C.chartAt C.a ∈ C.region)))
  have bx : seg D (B.chartAt B.a) x ⊆ Function.support E.P := by
    apply closed_end h _ E i.property
    intro p hp _ hw
    have y : B.chartAt B.a ∈ j.val.1.val := rb ▸ (cell_inside _ _ : B.chartAt B.a ∈ B.region)
    exact supp p hp _ y ((portions h).reverse_mem hw)
  obtain ⟨R,hx,ep,dl⟩ := C.leg h (by simp) ne (S := Function.support E.P)
    (by rw [rc]; exact i.val.1.property) cz (by rw [rc]; exact i.property)
  obtain ⟨T,hz,eq,dr⟩ := B.leg h (by simp) ne.symm (S := Function.support E.P)
    (by rw [rb]; exact j.val.1.property) bx (by rw [rb]; exact j.property)
  obtain ⟨u,fx,mem,px,pz,rz,same⟩ := R.axes h T ne hx hz ep dl eq dr
  obtain ⟨k,rk,mk,mv,act⟩ := reindex_frame h C u s fx E i rc mc
  exact axes_join h (C.shiftBy u) B (R.left_axis u) T.right_axis hs px pz rz same
    u fx mem t ht E i k j rk mk rb mb mv act

theorem step_law :
    letI := h.metric
    ∀ E : Stage (geometry h) π b past, E.StepData := by
  let _ := h.metric
  intro E
  apply step h E
  intro s hs x z ne
  exact Patch.small_pos.mono fun t ht =>
    all_segments h hs ne (Set.Ioo_subset_Icc_self ht) E

theorem laws (k : Type uk) [Field k] :
    letI := h.metric
    Laws k (geometry h) (Cover.radicals (ProperPair G)) := by
  let _ := h.metric
  constructor
  · intro W _ _ ρ d r E _ _ _
    exact step_law h E
  intro W _ _ ρ r E _ pos
  exact stage_exits h E pos

end CuspidalInduction.RootMotion.Actual
