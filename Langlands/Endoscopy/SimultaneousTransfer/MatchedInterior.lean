import Langlands.Endoscopy.SimultaneousTransfer.SliceStabilizer
import Langlands.Endoscopy.SimultaneousTransfer.RationalCorrespondence
import Langlands.Endoscopy.SimultaneousTransfer.StrongTransfer

/-! # Rational matches form an open set in the target group -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison
open scoped PointInstances
open private RegularSlice.project_mem from Langlands.Endoscopy.SimultaneousTransfer.StableIntegrand
open private NormChart.model_of_conj from Langlands.Endoscopy.SimultaneousTransfer.RationalCorrespondence
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- Points of the target group related to a regular rational source point. -/
def matchedLocus : Set (rationalPoints Y.H) :=
  {x | ∃ p : Regular X.α, A.N.Related x p.val}

theorem matched_geometric {x y : rationalPoints Y.H} (hx : x ∈ A.matchedLocus)
    (h : geometricConjugate Y.θ x y) : y ∈ A.matchedLocus := by
  obtain ⟨p, t, a, b, ha, hb⟩ := hx
  obtain ⟨v, hv⟩ := h
  exact ⟨p, t, a, b * v, ha, by rw [TwistedSpace.conj_mul, hb, hv]⟩

theorem matched_strong : A.matchedLocus ⊆ A.N.strongLocus := by
  rintro _ ⟨p, hp⟩
  exact A.N.strong_of_related (p := p) hp

variable [CharZero F]

private theorem matched_of_comm {x : rationalPoints Y.H} {p : rationalPoints X.G}
    (hr : A.N.Related x p) (hc : IsMulCommutative (RegularSlice.geometricStabilizer X.α p)) :
    x ∈ A.matchedLocus := by
  have hs : A.N.Strong x := by
    obtain ⟨t, a, b, ha, hb⟩ := hr
    rw [RegularSlice.geometricStabilizer, rationalExtend_eq_baseChangeBasePoint] at hc
    exact ⟨_, ⟨t, 1, b, TwistedSpace.conj_one _ _, hb⟩, NormChart.model_of_conj A.N.chart t a _ ha hc⟩
  exact ⟨⟨p, A.N.model_of_strong_related hs hr⟩, hr⟩

namespace NormLift
variable {A} {δ : Regular Y.φ} {p : Regular X.α} (L : A.NormLift δ p)
include L

theorem matched_target : ∀ᶠ v in 𝓝 (1 : neutralPoints (Y.S.projection δ).i),
    v.val * Y.E.project δ.val ∈ A.matchedLocus := by
  have h := RegularSlice.geometricStabilizer_near X.D.reductive X.D.finiteOrder (X.D.model p)
  have ht : Tendsto (fun v => (L.e.symm v).val) (𝓝 1) (𝓝 1) := by
    have hc := (continuous_subtype_val.continuousAt.comp (L.e.symm.continuousAt L.mem)).tendsto
    simpa only [Function.comp_def, L.inverse_one, OneMemClass.coe_one] using! hc
  filter_upwards [ht.eventually h, L.e.open_target.mem_nhds L.mem] with v hv hm
  apply A.matched_of_comm (p := (L.e.symm v).val * p.val)
  · obtain ⟨a, b, t, _, ha, hb, _⟩ := L.translate v hm v hm
    exact ⟨t, a, b, ha, hb⟩
  rw [hv (X.D.le p (L.e.symm v).property)]
  exact RegularSlice.geometricStabilizer_comm (X.D.model p)

theorem matched_slice : ∀ᶠ q in 𝓝 δ.val,
    q * δ.val⁻¹ ∈ (rationalTwist Y.φ).centralizer δ.val → Y.E.project q ∈ A.matchedLocus := by
  have hs := L.matched_target
  rw [nhds_subtype] at hs
  obtain ⟨U, hu, hU⟩ := hs
  have hc : Continuous (fun q => Y.E.project q * (Y.E.project δ.val)⁻¹) :=
    Y.E.continuous_project.mul continuous_const
  have ht := hc.tendsto δ.val
  rw [mul_inv_cancel] at ht
  filter_upwards [ht hu] with q hq
  intro hm
  have hv := RegularSlice.project_mem (Y.S.projection δ) _ hm
  rw [map_mul, map_inv] at hv
  have he : Y.E.project q * (Y.E.project δ.val)⁻¹ * Y.E.project δ.val ∈ A.matchedLocus :=
    @hU ⟨_, hv⟩ hq
  rwa [inv_mul_cancel_right] at he

theorem matched_interior : Y.E.project δ.val ∈ interior A.matchedLocus := by
  have hJ := Y.E.upstairs.isConnectedReductive
  have : IsAffineHom Y.J.X.hom := hJ.isAffineHom
  have h := RegularSlice.near hJ Y.E.innerUp δ L.matched_slice
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Y.E.isOpenMap_project.image_mem_nhds h)
  rintro _ ⟨x, ⟨q, hq, hs, g, hg⟩, rfl⟩
  apply A.matched_geometric (hq hs) (Y.E.geometric_project _)
  apply (StableRepresentatives.geometricConjugate_iff _ _ _).mpr
  refine ⟨rationalExtend F (AlgebraicClosure F) Y.J g, ?_⟩
  rw [← StableRepresentatives.conj_ext, hg]

end NormLift

theorem isOpen_matchedLocus : IsOpen A.matchedLocus := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨p, hp⟩
  obtain ⟨y, rfl⟩ := Y.S.action.surjective x
  have hs := A.N.strong_of_related (p := p) hp
  let δ : Regular Y.φ := ⟨y, Y.E.regular_of_strong A.N hs⟩
  obtain ⟨L⟩ := A.normLift δ p ⟨hs, p.property, hp⟩
  exact mem_interior_iff_mem_nhds.mp L.matched_interior

theorem interior_of_nonzero (f : X.tests.Test) (d : A.N.rows Y.E) (hd : A.rows.row d f ≠ 0) :
    Y.E.project d.val.val ∈ interior A.N.strongLocus := by
  apply interior_maximal A.matched_strong A.isOpen_matchedLocus
  by_contra h
  apply hd
  apply A.zero_unmatched d
  rintro ⟨p, hp⟩
  exact h ⟨⟨p, hp.2.1⟩, hp.2.2⟩

theorem transfer_compact (f : X.tests.Test) (var : A.SliceVariation) (hk : A.CompactRows f) :
    ∃ g : Y.tests.Test, (∀ y, g.val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus) ∧
      ∀ d : A.N.rows Y.E, Y.tests.orbital d.val g = A.rows.row d f :=
  A.transfer_strong f var hk (A.interior_of_nonzero f)

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
