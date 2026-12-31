import Langlands.Representation.CuspidalInduction.FrameInside

/-! Transfer the ambient factor tests first, then pass to the
parahoric pairs by the common-subgroup comparison. -/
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
variable {L : List ℝ≥0}
namespace Frame
variable (C B : Frame D L)

variable {M : List ℝ≥0} (R : Frame D M)
namespace Inside
variable {C R} (I : C.Inside R)
include I

theorem test (s : ℝ≥0) (z : D.ReducedBuilding) (hz : z ∈ R.points) :
    let K := strict h z s
    CompatibleGroups (C.up ⊓ K) (C.down ⊓ K)
      ((R.up ⊓ K) ⊔ (C.up ⊓ R.levi h s)) ((R.down ⊓ K) ⊔ (C.down ⊓ R.levi h s)) := by
  dsimp only
  obtain ⟨y,hy,rfl⟩ := hz
  have k := R.on_chart h s y
  have u : MovesGroup C.g (positive D.i R.v) R.up := by rw [← I.chart]; exact R.move _
  have q : MovesGroup C.g (positive D.i (-R.v)) R.down := by rw [← I.chart]; exact R.move _
  have k' : MovesGroup C.g ((Z h).moyPrasadPlus y s) (strict h (R.chartAt y) s) := by
    rw [← I.chart]
    exact k
  have l := I.middle h s hy
  have a : MovesGroup C.g (positive D.i C.v) C.up := C.move _
  have d : MovesGroup C.g (positive D.i (-C.v)) C.down := C.move _
  have test := staged_compat h.data h.blocks y s I.dir
  dsimp only at test
  have result := (a.inf k').compat (d.inf k') ((u.inf k').sup (a.inf l))
    ((q.inf k').sup (d.inf l)) test
  exact result



end Inside
end Frame
end CuspidalInduction.RootMotion.Actual
