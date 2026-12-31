import Langlands.Representation.CuspidalInduction.ActualContraction

/-! First carriers for actual depth cuts. The sign at a positive,
sufficiently small time is fixed by the initial value and the slope.
The selected representative may meet an extra eventual condition. -/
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

open AffineMap

theorem short_sign {L : List ℝ≥0} {x z : D.Apartment} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (a : x ∈ facetClosure (cuts D L) (lineMap x z s))
    (b : x ∈ facetClosure (cuts D L) (lineMap x z t)) :
    facetRel (cuts D L) (lineMap x z s) (lineMap x z t) := by
  intro ψ hψ
  by_cases e : SignType.sign (ψ x) = 0
  · have val (u : ℝ) : ψ (lineMap x z u) = u * ψ z := by
      rw [apply_lineMap,lineMap_apply_ring',sign_eq_zero_iff.mp e]
      ring
    rw [val,val,sign_mul,sign_mul,sign_pos hs,sign_pos ht]
  exact ((a ψ hψ).resolve_left e).symm.trans ((b ψ hψ).resolve_left e)

theorem short_carrier (L : List ℝ≥0) (p q : D.ReducedBuilding) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0, line h p q t ∈ cell D L (line h p q r) := by
  obtain ⟨⟨g,x,z,rfl,rfl⟩⟩ := pair h p q
  have lim : Tendsto (fun t : ℝ => lineMap x z t) (𝓝[>] 0) (𝓝 x) := by
    simpa only [lineMap_apply_zero] using
      ((lineMap_continuous (p := x) (q := z)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have near := lim.eventually (cut_near h L x)
  filter_upwards [Patch.small_pos,near] with r hr a
  filter_upwards [Patch.small_pos,near] with t ht b
  rw [formula h _ _ _ _ ⟨hr.1.le,hr.2.le⟩,formula h _ _ _ _ ⟨ht.1.le,ht.2.le⟩]
  exact ⟨g,_,_,rfl,rfl,short_sign hr.1 ht.1 a b⟩

theorem first_germs {L : List ℝ≥0} (hz : 0 ∈ L)
    (good : D.ReducedBuilding → D.ReducedBuilding → D.ReducedBuilding → Prop)
    (small : ∀ p q, p ≠ q → ∀ᶠ t : ℝ in 𝓝[>] 0, good p q (line h p q t)) :
    letI := h.metric
    ∃ first, FirstGerms (strata h hz) (seg D) first ∧
      (∀ p, first p p = p) ∧ ∀ p q, p ≠ q → good p q (first p q) := by
  let _ := h.metric
  have choose (p q : D.ReducedBuilding) : ∃ r ∈ Set.Ioo (0:ℝ) 1,
      (p ≠ q → good p q (line h p q r)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, line h p q t ∈ cell D L (line h p q r) := by
    have ok : ∀ᶠ r : ℝ in 𝓝[>] 0, p ≠ q → good p q (line h p q r) := by
      by_cases ne : p = q
      · exact Eventually.of_forall fun _ hn => (hn ne).elim
      exact (small p q ne).mono fun _ e _ => e
    exact (Patch.small_pos.and (ok.and (short_carrier h L p q))).exists
  choose r hr ok hit using choose
  let first := fun p q => line h p q (r p q)
  have near (p q) : first p q ∈ seg D p q := by
    rw [(portions h).range]
    exact ⟨_,Set.Ioo_subset_Icc_self (hr p q),rfl⟩
  exact ⟨first,(portions h).first_germs (A := strata h hz) (first := first) hit
    (whole h hz) near,fun p => singleton h p _ (near p p),ok⟩

end CuspidalInduction.RootMotion.Actual
