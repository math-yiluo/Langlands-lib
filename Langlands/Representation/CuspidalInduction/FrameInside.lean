import Langlands.Representation.CuspidalInduction.FramePlanes

set_option maxHeartbeats 160000

/-! Compatibility by stages for a pair of affine spans in a common
apartment. Only the smaller plane changes the middle direction. -/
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

structure Inside : Prop where
  chart : R.g = C.g
  sub : R.plane ≤ C.plane

namespace Inside
variable {C R} (I : C.Inside R)
include I

theorem maps : R.points ⊆ C.points := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,I.sub hy,by rw [chartAt,chartAt,I.chart]⟩

theorem dir : parallel (P := D) C.v R.v := by
  apply C.general.2
  have le := AffineSubspace.direction_le I.sub
  rw [plane,plane,direction_affineSpan,direction_affineSpan] at le
  exact le R.general.1

theorem middle (s : ℝ≥0) {y : D.Apartment} (hy : y ∈ R.plane) :
    MovesGroup C.g (RootMotion.middle D.i R.v ⊓ (Z h).moyPrasadPlus y s) (R.levi h s) := by
  rw [← I.chart]
  exact R.at_levi h s hy

def inner (I : C.Inside R) (s : ℝ≥0) :
    AtPoint (R.levi h s) (C.levi h s) C.up C.down := by
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have hy : R.a ∈ R.plane := subset_affineSpan ℝ _ (mem_facet_self _ _)
  have l : MovesGroup C.g (RootMotion.middle D.i C.v ⊓
      (RootMotion.middle D.i R.v ⊓ (Z h).moyPrasadPlus R.a s)) (C.levi h s) := by
    rw [← inf_assoc,inf_eq_left.mpr (middle_mono I.dir)]
    exact C.at_levi h s (I.sub hy)
  exact (I.middle h s hy).point (C.move _) l (C.move _) (C.move _)
    (ordered (P := D) C.v (inner_order h.data h.blocks R.a s I.dir))
    (h.data.normalizes C.v) (h.data.normalizes_opposite C.v) (h.data.radical_closed C.v) (h.data.radical_closed (-C.v))

end Inside
end Frame
end CuspidalInduction.RootMotion.Actual
