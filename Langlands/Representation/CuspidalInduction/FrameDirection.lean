import Langlands.Representation.CuspidalInduction.SignPanel

/-! At an oblique panel the terminal point need not be on the
normal line. Use the equality of its strict middle intersection. -/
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
    {w : TranslationSpace D.i} {y z : D.Apartment}

theorem chart_inside (hy : y ∈ C.plane) : C.chartAt y ∈ C.points := ⟨y,hy,rfl⟩

namespace Axis
variable {C} (B : C.Axis)

def terminal {s : ℝ≥0} (p : Slice.Step (Z h) s B.v B.a z) :
    AtPoint (strict h (C.chartAt z) s) (B.mid h s) B.plus B.minus := by
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have m : MovesGroup C.g (middle D.i B.v ⊓ (Z h).moyPrasadPlus z s) (B.mid h s) := by
    rw [← p.same]; exact C.move _
  exact (C.on_chart h s z).point (C.move _) m (C.move _) (C.move _)
    (ordered (P := D) B.v (strict_order h.data z s B.v)) (h.data.normalizes B.v)
    (h.data.normalizes_opposite B.v) (h.data.radical_closed B.v) (h.data.radical_closed (-B.v))

theorem terminal_test {s : ℝ≥0} (p : Slice.Step (Z h) s B.v B.a z) :
    let K := strict h (C.chartAt z) s
    CompatibleGroups (C.up ⊓ K) (C.down ⊓ K)
      ((B.plus ⊓ K) ⊔ (C.up ⊓ B.mid h s)) ((B.minus ⊓ K) ⊔ (C.down ⊓ B.mid h s)) := by
  dsimp only
  have k := C.on_chart h s z
  have l : MovesGroup C.g (middle D.i B.v ⊓ (Z h).moyPrasadPlus z s) (B.mid h s) := by
    rw [← p.same]; exact C.move _
  have a : MovesGroup C.g (positive D.i C.v) C.up := C.move _
  have d : MovesGroup C.g (positive D.i (-C.v)) C.down := C.move _
  have test := staged_compat h.data h.blocks z s B.parallel_dir
  dsimp only at test
  exact (a.inf k).compat (d.inf k) (((C.move _).inf k).sup (a.inf l))
    (((C.move _).inf k).sup (d.inf l)) test

end Axis
def direction (s : ℝ≥0) (hy : y ∈ C.plane) (hz : z ∈ C.plane)
    (hw : w ∈ C.plane.direction) (p : Slice.Step (Z h) s w y z) :
    (C.model h s).Direction (C.chart_inside hy) (C.chart_inside hz)
      (C.subgroup (positive D.i w)) (C.subgroup (positive D.i (-w))) := by
  let B : C.Axis := ⟨y,w,hy,hw⟩
  have h0 : C.chartAt y ∈ Set.range B.atTime := ⟨0,B.origin⟩
  have g := ((C.move _).inf (C.on_chart h s y)).mono ((C.move _).inf (C.on_chart h s z)) p.grow
  have q := ((C.move _).inf (C.on_chart h s z)).mono ((C.move _).inf (C.on_chart h s y)) p.shrink
  exact assemble_direction (C.model h s) (C.chart_inside hy) (C.chart_inside hz)
    (B.mid h s) B.plus B.minus (B.model h s).compact (B.inner h s)
    (B.point h s _ h0) (B.terminal h p) (B.test h s _ h0) (B.terminal_test h p) g q

end Frame

end CuspidalInduction.RootMotion.Actual
