import Langlands.Representation.CuspidalInduction.FrameCorrect

/-! Reach between arbitrary presentations of the same open cell.
Keep the transported directions on the second flat until applying
the four compatibility tests there. -/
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

theorem levi_eq (r : ℝ≥0) {x : D.ReducedBuilding} (hx : x ∈ C.points) :
    C.levi h r = C.subgroup (middle D.i C.v) ⊓ strict h x r := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact (C.at_levi h r hy).unique_target ((C.move _).inf (C.on_chart h r y))

theorem adjust_move {n : normalizerPoints D.i} {l : rationalPoints G}
    {U W : Subgroup (rationalPoints G)} (m : MovesGroup (B.g * n.val * C.g⁻¹) (C.subgroup U) W)
    (s : MovesGroup l⁻¹ U U) :
    MovesGroup (B.g * n.val * l⁻¹ * C.g⁻¹) (C.subgroup U) W := by
  have e := m.mul (((C.move _).mul s).mul (C.move _).inv)
  rwa [show B.g * n.val * C.g⁻¹ * (C.g * l⁻¹ * C.g⁻¹) =
    B.g * n.val * l⁻¹ * C.g⁻¹ by group] at e

theorem reach (hz : 0 ∈ L) (r : ℝ≥0)
    (eq : C.region = B.region) (x : D.ReducedBuilding) (hx : x ∈ C.region) :
    Nonempty ((C.model h r).Reach (B.model h r) x) := by
  obtain ⟨n,inc,fix⟩ := C.change h B hz eq
  have gen := (C.plane_map B n inc).2
  let w := translationAction D.i n C.v
  have p : parallel (P := D) B.v w := B.general.2 _ gen.1
  have q : parallel (P := D) w B.v := gen.2 _ B.general.1
  have hC := C.contains h hz hx
  have hB := B.contains h hz (eq ▸ hx)
  rw [C.coordinates h hz] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨l,hl,germ,fl⟩ := C.correct h B r n fix hy
  let u := B.g * n.val * l⁻¹ * C.g⁻¹
  have m : l⁻¹ ∈ middle D.i C.v := Subgroup.inv_mem _ hl.1
  have prod : GermProduct (strict h (C.chartAt y) r) (C.levi h r) C.up C.down u := by
    have e := (C.on_chart h r y).germ (C.at_levi h r (subset_affineSpan ℝ _ hy))
      (C.move _) (C.move _) germ
    rw [show C.g * (C.g⁻¹ * (B.g * n.val) * l⁻¹) * C.g⁻¹ = u by unfold u; group] at e
    exact e
  refine ⟨⟨u,_,_,B.pointOf h r w p q,B.compat h r w p q,prod,C.maps B n inc fl,?_,?_,?_⟩⟩
  · change MovesGroup u (C.levi h r) (B.levi h r)
    rw [C.levi_eq h r hC,B.levi_eq h r hB]
    exact (C.adjust_move B (C.move_middle B n inc) (MovesGroup.same m)).inf prod.normal
  · exact C.adjust_move B (C.move_root B n C.v (0 < ·)) (h.data.normalizes C.v l⁻¹ m)
  have neg := C.move_root B n (-C.v) (0 < ·)
  rw [map_neg] at neg
  exact C.adjust_move B neg (h.data.normalizes_opposite C.v l⁻¹ m)

end Frame
end CuspidalInduction.RootMotion.Actual
