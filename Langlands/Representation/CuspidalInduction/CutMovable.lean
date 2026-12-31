import Langlands.Representation.CuspidalInduction.DepthGrids
import Langlands.Representation.CuspidalInduction.Advance

/-! When adding a cut preserves dimension at a point of an old open
cell, both old generic directions are tangent to the new cell there.
A short shift then puts each weak radical intersection in the strict
subgroup at the same point. -/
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
variable {L : List ℝ≥0}
namespace Frame
variable (C B : Frame D L)

theorem weak_chart_move (r : ℝ≥0) (y : D.Apartment) :
    MovesGroup C.g ((Z h).moyPrasad y r) (weak h (C.chartAt y) r) := by
  rw [← weak_chart h y r]
  exact weak_conjugate h C.g _ _

theorem jump_free {M : List ℝ≥0} {s : ℝ≥0} (sm : s ∈ M)
    (x : D.Apartment) {v : TranslationSpace D.i}
    (hv : v ∈ vectorSpan ℝ (facet (cuts D M) x)) :
    C.subgroup (positive D.i v) ⊓ weak h (C.chartAt x) s ≤
      strict h (C.chartAt x) s := by
  apply ((C.move _).inf (C.weak_chart_move h s x)).mono (C.on_chart h s x)
  apply move_same h.data x s v
  filter_upwards [(tangent h hv).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with t ht
  exact (apartment_const (Z h) sm ht).2.symm

theorem quiet (hz : 0 ∈ L) {M : List ℝ≥0} (sub : L ⊆ M) {s : ℝ≥0} (sm : s ∈ M)
    {p : D.ReducedBuilding} (hp : p ∈ C.region) (same : grade D M p = grade D L p) :
    C.up ⊓ weak h p s ≤ strict h p s ∧ C.down ⊓ weak h p s ≤ strict h p s := by
  rw [C.coordinates h hz] at hp
  obtain ⟨x,hx,rfl⟩ := hp
  have h0 := sub hz
  unfold chartAt at same
  rw [grade_chart h h0,grade_chart h hz] at same
  have inc : facet (cuts D M) x ⊆ facet (cuts D L) x :=
    fun _ ht f hf => ht f (cuts_mono sub hf)
  have eq := Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ inc) same.ge
  have hv : C.v ∈ vectorSpan ℝ (facet (cuts D M) x) := by
    rw [eq,facet_eq_of_mem hx]; exact C.general.1
  exact ⟨C.jump_free h sm x hv,C.jump_free h sm x (Submodule.neg_mem _ hv)⟩

end Frame

variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)] [TotallyDisconnectedSpace (rationalPoints G)]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ (rationalPoints G) V}
    

theorem movable {b s : ℝ≥0} {past M : List ℝ≥0}
    (sub : 0 :: b :: past ⊆ M) (sm : s ∈ M) :
    letI := h.metric
    ∀ E : Stage (geometry h) π b past,
      E.cut.Movable E.weak ((geometry h).grid b past).A
        (strata h (L := M) (sub (by simp))) s := by
  let _ := h.metric
  intro E x same i hx
  have offered : ∃ C : Frame D (0 :: b :: past), C.region = i.1.val ∧ C.model h b = i.2.val :=
    i.2.property
  obtain ⟨C,he,model⟩ := offered
  change x ∈ i.1.val at hx
  rw [← he] at hx
  obtain ⟨a,d⟩ := C.quiet h (by simp) sub sm hx same
  change (∃ y, strict h y s = strict h x s ∧ i.2.val.U ⊓ weak h x s ≤ strict h y s) ∧
    ∃ y, strict h y s = strict h x s ∧ i.2.val.Q ⊓ weak h x s ≤ strict h y s
  rw [← model]
  exact ⟨⟨x,rfl,a⟩,x,rfl,d⟩

end CuspidalInduction.RootMotion.Actual
