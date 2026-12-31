import Langlands.Endoscopy.SimultaneousTransfer.MatchedNeighborhood
import Langlands.Endoscopy.SimultaneousTransfer.NormSupport
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex

/-! # Open locus of nonzero individual source orbital integrals on matching rows -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}

/-- Changing the centralizer normalization preserves the zero set. -/
theorem SourceSpace.fullIntegral_ne (p : Regular X.α) (f : X.tests.Test) :
    X.D.fullIntegral p f ≠ 0 ↔ X.tests.orbital p f ≠ 0 := by
  have hn : 0 < X.D.index p := by
    let Q := LeftQuotient ((neutralPoints (X.D.model p).i).subgroupOf
      ((rationalTwist X.α).centralizer p.val))
    have : Finite Q := (X.D.components p).finite
    have : Nonempty Q := ⟨leftQuotientMap _ 1⟩
    exact Nat.card_pos
  have nz : (X.D.index p : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← X.D.inv_index_mul_normalized centralizerIndex X.d, ne_eq, mul_eq_zero,
    or_iff_right (inv_ne_zero nz)]
  rfl

namespace LocalMatching
variable (A : LocalMatching X Y)

/-- At least one matching source orbital integral is nonzero, before summing. -/
def activeRows (f : X.tests.Test) : Set (A.N.rows Y.E) :=
  {d | ∃ p : Regular X.α, p.val ∈ A.N.locus Y.E d.val ∧ X.tests.orbital p f ≠ 0}

theorem active_of_ne {d : A.N.rows Y.E} {f : X.tests.Test} (h : A.rows.row d f ≠ 0) :
    d ∈ A.activeRows f := by
  by_contra hn
  exact h (A.row_zero d f fun p hp => Classical.byContradiction fun ne => hn ⟨p, hp, ne⟩)

variable [CharZero F]
namespace NormLift
variable {A} {δ : Regular Y.φ} {p : Regular X.α} (L : A.NormLift δ p)

/-- The distinguished source section alone gives a proper norm track. -/
theorem sectionTrack {T : Type u} [TopologicalSpace T] (d : T → A.N.rows Y.E)
    (hd : ∀ t, d t ∈ L.domain) (hc : Continuous (fun t => (d t).val)) (a : T) :
    A.NormTrack (fun t => (d t).val) (fun t => L.sectionPoint (d t)) a where
  common t := L.common_rows (hd t) (hd a)
  proper := by
    let q := fun t => L.sectionPoint (d t)
    have hs (t) : RegularSlice.Same (q a) (q t) := L.same_rows _ _
    refine RegularSlice.isProperMap_familyOrbit X.D q
      (H := (rationalTwist X.α).centralizer (q a).val)
      (fun t => (hs t).rational.le)
      (fun t => (X.D.le _).trans (hs t).rational.ge) (L.continuous_section d hd hc) ?_
    intro t
    refine Eventually.of_forall fun s => ?_
    have h := ((rationalTwist X.α).centralizer (q a).val).mul_mem
      (hs s) (((rationalTwist X.α).centralizer (q a).val).inv_mem (hs t))
    rwa [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at h

theorem locallyConstant_fullIntegral (f : X.tests.Test) :
    IsLocallyConstant (fun d : L.domain => X.D.fullIntegral (L.sectionPoint d.val) f) := by
  intro S
  apply CompactlyGeneratedSpace.isOpen'
  intro T _ _ _ d hc
  have hd : Continuous (fun t => (d t).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hc)
  have hl : IsLocallyConstant (fun t => X.D.fullIntegral (L.sectionPoint (d t).val) f) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    exact (L.sectionTrack (fun t => (d t).val) (fun t => (d t).property) hd a).fullTrack.constant f
  exact hl S

end NormLift

/-- No variation of matching factors is needed for persistence of a single nonzero term. -/
theorem isOpen_activeRows (f : X.tests.Test) : IsOpen (A.activeRows f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro d ⟨p, hp, hn⟩
  obtain ⟨L⟩ := A.normLift d.val p hp
  apply A.near_of_slice d (· ∈ A.activeRows f)
  · rintro b c he ⟨i, hi, hn'⟩
    refine ⟨i, ?_, hn'⟩
    rwa [← A.A.locus_eq b.val c.val 1 (by rw [map_one, one_mul]; exact he)]
  have h := (IsLocallyConstant.iff_eventually_eq _).mp (L.locallyConstant_fullIntegral f)
    ⟨d, (L.center d rfl).1⟩
  rw [nhds_subtype, nhds_subtype, nhds_subtype, comap_comap, comap_comap] at h
  obtain ⟨U, hu, hU⟩ := h
  filter_upwards [L.nearby, hu] with q hq hq'
  rintro b rfl hb
  have hd := hq b rfl hb
  refine ⟨_, L.mem_locus hd, (X.fullIntegral_ne _ _).mp ?_⟩
  have he : X.D.fullIntegral (L.sectionPoint b) f = X.D.fullIntegral (L.sectionPoint d) f :=
    @hU ⟨b, hd⟩ hq'
  rwa [he, (L.center d rfl).2, X.fullIntegral_ne]

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
