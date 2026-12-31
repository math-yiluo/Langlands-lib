import Langlands.Representation.CuspidalInduction.AxisModel

/-! The nested pair for the direction of an arbitrary line. In its
own orientation the strict radical intersections are monotone everywhere. -/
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

namespace Frame.Axis
variable {L : List ℝ≥0} {C : Frame D L} (B : C.Axis)

def inner (s : ℝ≥0) : AtPoint (B.mid h s) (C.levi h s) C.up C.down := by
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have l : MovesGroup C.g (middle D.i C.v ⊓
      (middle D.i B.v ⊓ (Z h).moyPrasadPlus B.a s)) (C.levi h s) := by
    rw [← inf_assoc,inf_eq_left.mpr (middle_mono B.parallel_dir)]
    exact C.at_levi h s B.ha
  exact (C.move _).point (C.move _) l (C.move _) (C.move _)
    (ordered (P := D) C.v (inner_order h.data h.blocks B.a s B.parallel_dir))
    (h.data.normalizes C.v) (h.data.normalizes_opposite C.v) (h.data.radical_closed C.v) (h.data.radical_closed (-C.v))

theorem test (s : ℝ≥0) (z : D.ReducedBuilding) (hz : z ∈ Set.range B.atTime) :
    let K := strict h z s
    CompatibleGroups (C.up ⊓ K) (C.down ⊓ K)
      ((B.plus ⊓ K) ⊔ (C.up ⊓ B.mid h s)) ((B.minus ⊓ K) ⊔ (C.down ⊓ B.mid h s)) := by
  dsimp only
  obtain ⟨t,rfl⟩ := hz
  let y := ray (P := D) B.a B.v t
  have k := C.on_chart h s y
  have l := B.moves_mid h s t
  have a : MovesGroup C.g (positive D.i C.v) C.up := C.move _
  have d : MovesGroup C.g (positive D.i (-C.v)) C.down := C.move _
  have p := staged_compat h.data h.blocks y s B.parallel_dir
  dsimp only at p
  exact (a.inf k).compat (d.inf k) (((C.move _).inf k).sup (a.inf l))
    (((C.move _).inf k).sup (d.inf l)) p

theorem increasing (s : ℝ≥0) {t r : ℝ} (tr : t ≤ r) :
    B.plus ⊓ strict h (B.atTime t) s ≤ B.plus ⊓ strict h (B.atTime r) s :=
  ((C.move _).inf (C.on_chart h s _)).mono ((C.move _).inf (C.on_chart h s _))
    (grow h.data B.a s B.v tr)

theorem decreasing (s : ℝ≥0) {t r : ℝ} (tr : t ≤ r) :
    B.minus ⊓ strict h (B.atTime r) s ≤ B.minus ⊓ strict h (B.atTime t) s :=
  ((C.move _).inf (C.on_chart h s _)).mono ((C.move _).inf (C.on_chart h s _))
    (shrink h.data B.a s B.v tr)

theorem portion (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    line h (B.atTime 0) (B.atTime 1) t = B.atTime t := by
  rw [B.origin,atTime,ray,one_smul,chartAt,chartAt,formula h _ _ _ _ ht,
    AffineMap.lineMap_apply,vadd_vsub]
  rfl

end Frame.Axis

end CuspidalInduction.RootMotion.Actual
