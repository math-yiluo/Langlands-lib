import Langlands.Representation.CuspidalInduction.CellTangent
import Langlands.Representation.CuspidalInduction.ShiftProducts


/-! Flat models in translated apartments of the KP reduced building.
Each model uses the full affine span of the depth cell. -/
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

theorem compact_chart (x : D.Apartment) (r : ℝ≥0) :
    IsCompact ((Z h).moyPrasadPlus x r : Set (rationalPoints G)) := by
  let _ := h.metric
  rw [← chart h]
  exact h.level.compact _ _

structure Frame (D : ParahoricBuildingData G) (L : List ℝ≥0) where
  g : rationalPoints G
  a : D.Apartment
  v : TranslationSpace D.i
  general : General D (vectorSpan ℝ (facet (cuts D L) a)) v

variable {L : List ℝ≥0}
namespace Frame
variable (C : Frame D L)

def chartAt (y : D.Apartment) := C.g • D.apartmentMap y
def region := cell D L (C.chartAt C.a)
def plane := affineSpan ℝ (facet (cuts D L) C.a)
def points := C.chartAt '' (C.plane : Set D.Apartment)
def subgroup (H : Subgroup (rationalPoints G)) := H.map (MulAut.conj C.g).toMonoidHom
def up := C.subgroup (positive D.i C.v)
def down := C.subgroup (positive D.i (-C.v))
def levi (r : ℝ≥0) := C.subgroup (middle D.i C.v ⊓ (Z h).moyPrasadPlus C.a r)

theorem move (H : Subgroup (rationalPoints G)) : MovesGroup C.g H (C.subgroup H) :=
  MovesGroup.of_map rfl

theorem on_chart (r : ℝ≥0) (y : D.Apartment) :
    MovesGroup C.g ((Z h).moyPrasadPlus y r) (strict h (C.chartAt y) r) := by
  rw [← chart h y r]
  exact conjugate h C.g _ _

theorem at_levi (r : ℝ≥0) {y : D.Apartment} (hy : y ∈ C.plane) :
    MovesGroup C.g (middle D.i C.v ⊓ (Z h).moyPrasadPlus y r) (C.levi h r) := by
  rw [← middle_strict h.data r (plane_direction C.general hy)]
  exact C.move _

def pointOf (r : ℝ≥0) (w : TranslationSpace D.i)
    (p : parallel (P := D) C.v w) (q : parallel (P := D) w C.v)
    (z : D.ReducedBuilding) (hz : z ∈ C.points) :
    AtPoint (strict h z r) (C.levi h r) (C.subgroup (positive D.i w))
      (C.subgroup (positive D.i (-w))) := by
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let y := Classical.choose hz
  have hy : y ∈ C.plane ∧ C.chartAt y = z := Classical.choose_spec hz
  have mid : MovesGroup C.g (middle D.i w ⊓ (Z h).moyPrasadPlus y r) (C.levi h r) := by
    rw [same_zero q p]
    exact C.at_levi h r hy.1
  rw [← hy.2]
  exact (C.on_chart h r y).point (C.move _) mid (C.move _) (C.move _)
    (ordered (P := D) w (strict_order h.data y r w)) (h.data.normalizes w)
    (h.data.normalizes_opposite w) (h.data.radical_closed w) (h.data.radical_closed (-w))

def model (r : ℝ≥0) : FlatModel (fun z => strict h z r) where
  pts := C.points
  L := C.levi h r
  U := C.up
  Q := C.down
  compact := by
    let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
    let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    have cp := compact_middle (P := D) C.v (strict_order h.data C.a r C.v) (compact_chart h C.a r)
    exact isCompact_iff_compactSpace.mp ((C.move _).compact (isCompact_iff_compactSpace.mpr cp))
  atPt := C.pointOf h r C.v (fun _ e => e) (fun _ e => e)

theorem compat (r : ℝ≥0) (w : TranslationSpace D.i)
    (p : parallel (P := D) C.v w) (q : parallel (P := D) w C.v)
    (z : D.ReducedBuilding) (hz : z ∈ C.points) :
    ((C.model h r).atPt z hz).D.Compatible (C.pointOf h r w p q z hz).D := by
  obtain ⟨y,_,rfl⟩ := hz
  have k := C.on_chart h r y
  apply AtPoint.compat_from_groups
  exact ((C.move _).inf k).compat ((C.move _).inf k) ((C.move _).inf k)
    ((C.move _).inf k) (same_compat h.data h.blocks y r p q)

include h in
theorem coordinates (hz : 0 ∈ L) :
    C.region = C.chartAt '' facet (cuts D L) C.a :=
  cell_chart h hz _ _

include h in
theorem contains (hz : 0 ∈ L) : C.region ⊆ C.points := by
  rw [C.coordinates h hz]
  exact Set.image_mono (subset_affineSpan ℝ _)

end Frame
end CuspidalInduction.RootMotion.Actual
