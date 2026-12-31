import Langlands.Representation.CuspidalInduction.FramePlanes
import Langlands.Representation.CuspidalInduction.FlatModelExt
import Langlands.Representation.CuspidalInduction.RefinedTop

/-! Further cuts of full rank preserve not only the two radicals but the
entire offered flat model, including its point set and compact Levi group. -/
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

variable {L M : List ℝ≥0}

theorem comparable_direction (a : D.Apartment) (le : L ⊆ M)
    (eq : CutSpace.rank (cuts D M) a = CutSpace.rank (cuts D L) a) :
    vectorSpan ℝ (facet (cuts D M) a) = vectorSpan ℝ (facet (cuts D L) a) := by
  have inc : facet (cuts D M) a ⊆ facet (cuts D L) a := fun _ hx f hf => hx f (cuts_mono le hf)
  exact Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ inc) eq.ge

theorem Frame.recut (C : Frame D L) (hL : 0 ∈ L) (hM : 0 ∈ M) (comp : L ⊆ M ∨ M ⊆ L)
    {p : D.ReducedBuilding} (hp : p ∈ C.region) (same : grade D M p = grade D L p) :
    ∃ B : Frame D M, B.region = cell D M p ∧ ∀ r, C.model h r = B.model h r := by
  rw [C.coordinates h hL] at hp
  obtain ⟨x,hx,rfl⟩ := hp
  unfold chartAt at same
  rw [grade_chart h hM,grade_chart h hL] at same
  have dir : vectorSpan ℝ (facet (cuts D M) x) = vectorSpan ℝ (facet (cuts D L) C.a) := by
    rw [← facet_eq_of_mem hx]
    exact comp.elim (fun le => comparable_direction x le same)
      (fun le => (comparable_direction x le same.symm).symm)
  let B : Frame D M := ⟨C.g,x,C.v,by rw [dir];exact C.general⟩
  have m : x ∈ C.plane := subset_affineSpan ℝ _ hx
  have bm : x ∈ B.plane := subset_affineSpan ℝ _ (mem_facet_self _ x)
  have plane : B.plane = C.plane := by
    apply AffineSubspace.ext_of_direction_eq _ ⟨x,bm,m⟩
    unfold plane
    rw [direction_affineSpan,direction_affineSpan]
    exact dir
  refine ⟨B,rfl,fun r => FlatModel.identical _ _ ?_ ?_ rfl rfl⟩
  · change C.points = B.points
    unfold points
    rw [plane]
    rfl
  exact (C.at_levi h r m).unique_target (B.move _)

end CuspidalInduction.RootMotion.Actual
