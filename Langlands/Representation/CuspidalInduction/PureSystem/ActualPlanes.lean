import Langlands.Representation.CuspidalInduction.PureSystem.Planes
import Langlands.Representation.CuspidalInduction.FramePassage
import Langlands.Representation.CuspidalInduction.FrameRay

/-! Incident spans and smaller flats for the reduced building, independently of support. -/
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

open CuspidalInduction.LocalCenter

theorem Frame.open_levi {L : List ℝ≥0} (C : Frame D L) (b s : ℝ≥0) :
    IsOpen ((C.levi h b).subgroupOf (C.levi h s) : Set (C.levi h s)) := by
  let _ := h.metric
  let x := C.chartAt C.a
  have hx : x ∈ C.points := ⟨C.a,subset_affineSpan ℝ _ (mem_facet_self _ _),rfl⟩
  have eq : ((C.levi h b).subgroupOf (C.levi h s) : Set (C.levi h s)) =
      Subtype.val ⁻¹' (strict h x b : Set (rationalPoints G)) := by
    ext g
    change g.val ∈ C.levi h b ↔ g.val ∈ strict h x b
    have hg := (show C.levi h s ≤ C.subgroup (middle D.i C.v) ⊓ strict h x s from
      (C.levi_eq h s hx).le) g.property
    rw [C.levi_eq h b hx]
    exact ⟨fun a => a.2,fun a => ⟨hg.1,a⟩⟩
  rw [eq]
  exact (h.level.isOpen x b).preimage continuous_subtype_val

theorem Frame.refined_model {L M : List ℝ≥0} (C : Frame D L) (hz : 0 ∈ L)
    (sub : L ⊆ M) (s : ℝ≥0) :
    letI := h.metric
    ∀ x ∈ closure C.region, ∃ R : Frame D M, R.region = cell D M x ∧
      Nonempty (Subflat (C.model h s) (R.model h s)) := by
  let _ := h.metric
  intro x hit
  change x ∈ closure (cell D L (C.g • D.apartmentMap C.a)) at hit
  rw [cell_closure h hz] at hit
  obtain ⟨y,hy,ey⟩ := hit
  obtain ⟨v,hv⟩ := exists_general D (vectorSpan ℝ (facet (cuts D M) y))
  let R : Frame D M := ⟨C.g,y,v,hv⟩
  have I : C.Inside R := ⟨rfl,C.refined_plane h sub hy⟩
  refine ⟨R,congrArg (cell D M) ey,⟨I.maps,I.inner h s,?_⟩⟩
  exact fun z hz => ((C.model h s).atPt z (I.maps hz)).staged
    ((R.model h s).atPt z hz) (I.inner h s) (I.test h s z hz)

theorem planeFacts :
    letI := h.metric
    PlaneFacts (geometry h) := by
  let _ := h.metric
  constructor
  · rintro b l y _ ⟨C,e,rfl⟩
    rw [← e]
    exact C.closed_inside h (by simp)
  · rintro b l y _ ⟨C,e,rfl⟩ z hz
    obtain ⟨B,inc,sub,u,q,rk⟩ := C.full_through h (by simp) z hz
    have ha : C.chartAt C.a ∈ ((geometry h).grid b l).A.cell y := by
      rw [← e]
      exact cell_inside _ _
    refine ⟨B.chartAt B.a,sub (cell_inside _ _),inc,?_,B.model h b,⟨B,rfl,rfl⟩,u,q⟩
    exact rk.trans (((geometry h).grid b l).A.rank ha)
  · rintro b l y _ ⟨C,e,rfl⟩ m sub x hit
    have inc : x ∈ closure C.region := by rw [e]; exact hit
    have le : 0 :: b :: l ⊆ 0 :: b :: m := by
      intro t ht
      simp only [List.mem_cons] at ht ⊢
      exact ht.imp_right fun a => a.imp_right fun c => sub c
    obtain ⟨R,eq,k⟩ := C.refined_model h (by simp) le b x inc
    exact ⟨R.model h b,⟨R,eq,rfl⟩,k⟩
  · rintro b l y _ ⟨C,e,rfl⟩ s hs
    refine ⟨C.model h s,⟨rfl,rfl,rfl,C.nested h hs.le,C.open_levi h b s⟩,?_⟩
    intro x hit
    have inc : x ∈ closure C.region := by rw [e]; exact hit
    have le : 0 :: b :: l ⊆ 0 :: s :: b :: l := by
      intro t ht
      simp only [List.mem_cons] at ht ⊢
      exact ht.imp_right Or.inr
    obtain ⟨R,eq,k⟩ := C.refined_model h (by simp) le s x inc
    exact ⟨R.model h s,⟨R,eq,rfl⟩,k⟩

end CuspidalInduction.RootMotion.Actual
