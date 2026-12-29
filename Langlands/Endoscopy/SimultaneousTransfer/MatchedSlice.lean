import Langlands.Endoscopy.SimultaneousTransfer.NormSection
import Langlands.Endoscopy.SimultaneousTransfer.NormSlice
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum

/-! # Local constancy on the domain of a centralizer norm section -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances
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

/-- Root and pairing variation only on compact families in the two centralizer slices. -/
def SliceVariation : Prop :=
  ∀ {T : Type u} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {d : T → Regular Y.φ} {p : T → Regular X.α} {a : T} (B : A.NormTrack d p a),
    Continuous d → (∀ t, RegularSlice.Same (d a) (d t)) →
    (∀ t, RegularSlice.Same (p a) (p t)) → Nonempty (A.A.relative.Variation B.pair a)

namespace NormLift
variable {A} {δ : Regular Y.φ} {p : Regular X.α} (L : A.NormLift δ p)

theorem same_target {d b : A.N.rows Y.E} (hd : d ∈ L.domain) (hb : b ∈ L.domain) :
    RegularSlice.Same d.val b.val := by
  have : IsAffineHom Y.J.X.hom := Y.E.upstairs.isConnectedReductive.isAffineHom
  have hs (c : A.N.rows Y.E) (hc : c ∈ L.domain) : RegularSlice.Same δ c.val := by
    obtain ⟨v, _, hv⟩ := hc
    apply (Y.S.projection δ).fixes
    rw [map_mul, map_inv, ← hv]
    exact v.property
  unfold RegularSlice.Same
  rw [← (hs d hd).rational]
  let H := (rationalTwist Y.φ).centralizer δ.val
  have h := H.mul_mem (hs b hb) (H.inv_mem (hs d hd))
  rwa [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at h

variable [CharZero F] (var : A.SliceVariation)

/-- Every compact family in the domain admits a matching branch at each parameter. -/
def branch (var : A.SliceVariation) {T : Type u} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (d : T → A.N.rows Y.E) (hd : ∀ t, d t ∈ L.domain) (hc : Continuous (fun t => (d t).val))
    (a : T) : A.Branch a := by
  let B := (L.enumeration d hd a).some
  refine B.branchOfSlice (L.continuous_section d hd hc)
    (fun t => L.same_rows (d a) (d t)) hc.continuousAt ?_
  intro j
  apply var _ hc (fun t => L.same_target (hd a) (hd t))
  intro t
  rw [B.center]
  exact (B.joint t j).same (L.same_rows (d a) (d t))

include var in
theorem locallyConstant_row (f : X.tests.Test) :
    IsLocallyConstant (fun d : L.domain => A.rows.row d.val f) := by
  intro S
  apply CompactlyGeneratedSpace.isOpen'
  intro T _ _ _ d hc
  have hd : Continuous (fun t => (d t).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hc)
  have hl : IsLocallyConstant (fun t => A.rows.row (d t).val f) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    exact (L.branch var (fun t => (d t).val) (fun t => (d t).property) hd a).constant
      matchingCovariance matchingSum f
  exact hl S

include L var in
theorem near_row (d : A.N.rows Y.E) (hd : d.val = δ) (f : X.tests.Test) :
    ∀ᶠ q in 𝓝 δ.val, ∀ b : A.N.rows Y.E, b.val.val = q →
      RegularSlice.Same δ b.val → A.rows.row b f = A.rows.row d f := by
  have h := (IsLocallyConstant.iff_eventually_eq _).mp (L.locallyConstant_row var f)
    ⟨d, (L.center d hd).1⟩
  rw [nhds_subtype, nhds_subtype, nhds_subtype, comap_comap, comap_comap, hd] at h
  obtain ⟨U, hu, hU⟩ := h
  filter_upwards [L.nearby, hu] with q hq hq'
  rintro b rfl hb
  exact @hU ⟨b, hq b rfl hb⟩ hq'

end NormLift
end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
