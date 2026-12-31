import Langlands.Representation.CuspidalInduction.DepthGrids

/-! A line through an arbitrary point of the old affine plane, with
one fixed compact middle intersection at the chosen depth. -/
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

structure Axis where
  a : D.Apartment
  v : TranslationSpace D.i
  ha : a ∈ C.plane
  hv : v ∈ C.plane.direction

namespace Axis
variable {C} (B : C.Axis)

def atTime (t : ℝ) := C.chartAt (ray (P := D) B.a B.v t)
def plus := C.subgroup (positive D.i B.v)
def minus := C.subgroup (positive D.i (-B.v))
def mid (s : ℝ≥0) := C.subgroup (middle D.i B.v ⊓ (Z h).moyPrasadPlus B.a s)

theorem origin : B.atTime 0 = C.chartAt B.a := by rw [atTime,ray,zero_smul,zero_vadd]

theorem sub : Set.range B.atTime ⊆ C.points := by
  rintro _ ⟨t,rfl⟩
  exact ⟨_,C.plane.vadd_mem_of_mem_direction (C.plane.direction.smul_mem t B.hv) B.ha,rfl⟩

theorem parallel_dir : parallel (P := D) C.v B.v := by
  apply C.general.2
  rw [← direction_affineSpan]
  exact B.hv

theorem moves_mid (s : ℝ≥0) (t : ℝ) :
    MovesGroup C.g (middle D.i B.v ⊓
      (Z h).moyPrasadPlus (ray (P := D) B.a B.v t) s) (B.mid h s) := by
  have p : parallel (P := D) B.v (ray (P := D) B.a B.v t -ᵥ B.a) := by
    rw [ray,vadd_vsub]
    exact parallel_mul (P := D) B.v t
  rw [← middle_strict h.data s p]
  exact C.move _

def point (s : ℝ≥0) (z : D.ReducedBuilding) (hz : z ∈ Set.range B.atTime) :
    AtPoint (strict h z s) (B.mid h s) B.plus B.minus := by
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let t := Classical.choose hz
  have eq : B.atTime t = z := Classical.choose_spec hz
  rw [← eq]
  exact (C.on_chart h s _).point (C.move _) (B.moves_mid h s t) (C.move _) (C.move _)
    (ordered (P := D) B.v (strict_order h.data _ s B.v)) (h.data.normalizes B.v)
    (h.data.normalizes_opposite B.v) (h.data.radical_closed B.v) (h.data.radical_closed (-B.v))

def model (s : ℝ≥0) : FlatModel (fun z => strict h z s) where
  pts := Set.range B.atTime
  L := B.mid h s
  U := B.plus
  Q := B.minus
  compact := by
    let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
    let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    have cp := compact_middle (P := D) B.v (strict_order h.data B.a s B.v) (compact_chart h B.a s)
    exact isCompact_iff_compactSpace.mp ((C.move _).compact (isCompact_iff_compactSpace.mpr cp))
  atPt := B.point h s

theorem norm (s : ℝ≥0) : ∀ l ∈ B.mid h s, MovesGroup l B.minus B.minus := by
  have n := (C.move (middle D.i B.v)).normalizes (C.move _) (h.data.normalizes_opposite B.v)
  exact fun l hl => n l (Subgroup.map_mono (inf_le_left : middle D.i B.v ⊓
    (Z h).moyPrasadPlus B.a s ≤ _) hl)

end Axis
end Frame

end CuspidalInduction.RootMotion.Actual
