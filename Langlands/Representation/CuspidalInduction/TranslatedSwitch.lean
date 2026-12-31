import Langlands.Representation.CuspidalInduction.SignSwitch
import Langlands.Representation.CuspidalInduction.MoveSwitch

/-! Conjugate the test element, subgroup predicates, and supported
segment into the standard apartment, then transport the switch back. -/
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

open scoped RealInnerProductSpace
open CutSpace
variable {L : List ℝ≥0} {x y z : D.Apartment} {w : TranslationSpace D.i}

namespace Frame
variable (C : Frame D L)

theorem translated_switch (hz : 0 ∈ L)
    (ac : CutSpace.Across (cuts D L) y z w x)
    (wy : w ∈ vectorSpan ℝ (facet (cuts D L) y)) (wz : w ∈ vectorSpan ℝ (facet (cuts D L) z))
    {R : Set D.ReducedBuilding} (inv : ∀ g : rationalPoints G, ∀ t ∈ R, g • t ∈ R) :
    letI := h.metric
    CutSpace.rank (cuts D L) y = (strata h hz).dim R →
    let U := C.subgroup (positive D.i w)
    let Q := C.subgroup (positive D.i (-w))
    ∀ m ∈ U ⊓ strict h (C.chartAt z) 0,
    m ∉ U ⊓ strict h (C.chartAt y) 0 →
    seg D (m • C.chartAt y) (C.chartAt y) ⊆ R →
    Switch (U ⊓ strict h (C.chartAt z) 0) (Q ⊓ strict h (C.chartAt y) 0) m := by
  let _ := h.metric
  intro rank U Q m hm small path
  have u := C.move (positive D.i w)
  have q := C.move (positive D.i (-w))
  have a := u.inf (C.on_chart h 0 z)
  have b := u.inf (C.on_chart h 0 y)
  have c := q.inf (C.on_chart h 0 y)
  apply a.switch_back c
  refine sign_switch h hz ac wy wz inv rank _ ?_ ?_ ?_
  · simpa only [inv_inv] using (a.inv m).mp hm
  · intro mem
    apply small
    simpa only [show C.g*(C.g⁻¹*m*C.g)*C.g⁻¹ = m by group] using (b _).mp mem
  intro p hp
  suffices good : C.g • p ∈ R by simpa using inv C.g⁻¹ _ good
  apply path
  rw [seg_line h] at hp ⊢
  obtain ⟨t,ht,rfl⟩ := hp
  refine ⟨t,ht,?_⟩
  rw [← line_smul h _ _ _ _ ht,← mul_smul,show C.g*(C.g⁻¹*m*C.g) = m*C.g by group,mul_smul]
  rfl

end Frame

end CuspidalInduction.RootMotion.Actual
