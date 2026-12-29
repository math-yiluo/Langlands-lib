import Langlands.Endoscopy.SimultaneousTransfer.NormBranch
import Langlands.Endoscopy.SimultaneousTransfer.RegularOrbit

/-! # Matching branches from a distinguished centralizer slice -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison StableRepresentatives
open scoped PointInstances
open private RegularSlice.near_conj RegularSlice.conj_iff
  from Langlands.Endoscopy.SimultaneousTransfer.StableTransport
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {T : Type v}
local notation "K" => AlgebraicClosure F
local notation "up" => rationalExtend F (AlgebraicClosure F) G

theorem jointConjugate.same [IsAffineHom G.X.hom] {p q r s : Regular α}
    (e : jointConjugate α p.val q.val r.val s.val) (h : RegularSlice.Same p q) :
    RegularSlice.Same r s := by
  obtain ⟨x, hx, hy⟩ := e
  change (rationalTwist α).conj (s.val * r.val⁻¹) r.val = r.val
  apply ext_injective
  rw [conj_ext, map_mul, map_inv, ← hx, ← hy, ← TwistedSpace.conj_mul, RegularSlice.conj_iff]
  have he : x * ((twistK α).conj x (up q.val) * ((twistK α).conj x (up p.val))⁻¹) * x⁻¹ =
      up (q.val * p.val⁻¹) := by
    rw [twistK_conj, twistK_conj, map_mul, map_inv]
    group
  rw [he]
  change (twistK α).conj _ _ = _
  rw [← conj_ext, show (rationalTwist α).conj _ _ = _ from h]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace T]

private theorem continuous_transport [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {p q : T → Regular α} (hp : Continuous (fun t => (p t).val))
    (x : rationalPoints (baseChanged F K G))
    (hx : ∀ t, (twistK α).conj x (up (p t).val) = up (q t).val) :
    Continuous (fun t => (q t).val) := by
  rw [continuous_iff_continuousAt]
  intro t U hU
  change ∀ᶠ s in 𝓝 t, (q s).val ∈ U
  filter_upwards [(hp.tendsto t).eventually
    (RegularSlice.near_conj (p := p t) (hx t) hU)] with s hs
  exact hs _ (hx s)

namespace LocalMatching.NormEnumeration
variable {X : SourceSpace F} {Y : StableSpace F} {A : LocalMatching X Y}
  {a : T} {point : T → A.N.rows Y.E} {P : A.N.rows Y.E → Regular X.α}
  (B : A.NormEnumeration a point P)

omit [TopologicalSpace T] in
/-- One geometric conjugator works on an entire track. -/
theorem fixed_conjugator (j : ↥(B.R (point a)).reps) :
    ∃ x, ∀ t, (twistK X.α).conj x (rationalExtend F K X.G (P (point t)).val) =
      rationalExtend F K X.G (B.track j t).val := by
  obtain ⟨x, hx, _⟩ := B.joint a j
  refine ⟨x, fun t => ?_⟩
  obtain ⟨y, hy, h⟩ := B.joint t j
  exact (((B.common t).equations (X.D.model (P (point a))) (X.D.model (P (point t)))
    x y).mp (hx.trans hy.symm)).trans h

theorem continuous_track (hp : Continuous (fun t => (P (point t)).val))
    (j : ↥(B.R (point a)).reps) : Continuous (fun t => (B.track j t).val) := by
  obtain ⟨x, hx⟩ := B.fixed_conjugator j
  exact continuous_transport (p := fun t => P (point t)) (q := B.track j) hp x hx

variable [CharZero F] (hp : Continuous (fun t => (P (point t)).val))
  (slice : ∀ t, RegularSlice.Same (P (point a)) (P (point t)))
include hp slice

theorem proper_of_slice (j : ↥(B.R (point a)).reps) : IsProperMap (B.orbit j) := by
  have hs (t : T) : RegularSlice.Same (B.track j a) (B.track j t) := by
    rw [B.center]
    exact (B.joint t j).same (slice t)
  refine RegularSlice.isProperMap_familyOrbit X.D (B.track j)
    (H := (rationalTwist X.α).centralizer (B.track j a).val)
    (fun t => (hs t).rational.le)
    (fun t => (X.D.le _).trans (hs t).rational.ge) (B.continuous_track hp j) ?_
  intro t
  refine Eventually.of_forall fun s => ?_
  have h := ((rationalTwist X.α).centralizer (B.track j a).val).mul_mem
    (hs s) (((rationalTwist X.α).centralizer (B.track j a).val).inv_mem (hs t))
  rwa [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at h

theorem trackOfSlice (j : ↥(B.R (point a)).reps) :
    A.NormTrack (fun t => (point t).val) (B.track j) a :=
  B.normTrack j (B.proper_of_slice hp slice j)

/-- Form the matching branch using only the distinguished section for the orbit estimates. -/
def branchOfSlice [LocallyCompactSpace T]
    (hp : Continuous (fun t => (P (point t)).val))
    (slice : ∀ t, RegularSlice.Same (P (point a)) (P (point t)))
    (continuous : ContinuousAt (fun t => (point t).val) a)
    (variation : ∀ j, Nonempty (A.A.relative.Variation (B.trackOfSlice hp slice j).pair a)) :
    A.Branch a :=
  B.branch continuous (B.proper_of_slice hp slice) variation

end LocalMatching.NormEnumeration
end Langlands.Endoscopy.SimultaneousTransfer
