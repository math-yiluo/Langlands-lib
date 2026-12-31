import Langlands.Endoscopy.SimultaneousTransfer.RegularRestriction
import Langlands.Endoscopy.SimultaneousTransfer.RegularSaturation
import Langlands.Endoscopy.SimultaneousTransfer.SingularPairs
import Langlands.Endoscopy.SimultaneousTransfer.NormBound

/-! # Limits of norms of active regular classes -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis StableRepresentatives
open scoped PointInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

open private Auxiliary.regular_of_fixed_le
  from Langlands.Endoscopy.SimultaneousTransfer.NormAuxiliaryRegular

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- Projected norms where at least one matching regular source evaluation is nonzero. -/
def activeLocus (x : X.tests.Q) : Set (rationalPoints Y.H) :=
  {y | ∃ p : Regular X.α, A.N.Related y p.val ∧ X.tests.eval p x ≠ 0}

theorem active_geometric {x : X.tests.Q} {y z : rationalPoints Y.H}
    (hy : y ∈ A.activeLocus x) (h : geometricConjugate Y.θ y z) : z ∈ A.activeLocus x := by
  obtain ⟨p, ⟨t, a, b, ha, hb⟩, hn⟩ := hy
  obtain ⟨v, hv⟩ := h
  exact ⟨p, ⟨t, a, b * v, ha, by rw [TwistedSpace.conj_mul, hb, hv]⟩, hn⟩

theorem active_subset_matched (x : X.tests.Q) : A.activeLocus x ⊆ A.matchedLocus := by
  rintro _ ⟨p, hp, _⟩
  exact ⟨p, hp⟩

variable [CharZero F]

theorem regular_target {y : rationalPoints Y.H} (hy : A.N.Strong y) :
    Nonempty (RegularModel Y.θ y) := by
  obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt Y.θ y).hom
  have hZ := A.N.target_torus hy hi
  let T : CommGroupScheme (Spec (CommRingCat.of F)) := { Z with comm := hZ.isCommMonObj }
  exact Auxiliary.regular_of_fixed_le (T := T) y i hZ hc hi.2.ge
    Y.E.downstairs.isConnectedReductive Y.E.innerDown

theorem active_subset_normRegion {x : X.tests.Q} (hx : x ∈ A.boundedClasses) :
    ∃ S : Set (rationalPoints X.G), IsCompact S ∧
      (∀ p ∈ S, Nonempty (RegularModel X.α p)) ∧ A.activeLocus x ⊆ A.N.normRegion S := by
  obtain ⟨S, hc, hr, h⟩ := hx
  refine ⟨S, hc, hr, ?_⟩
  rintro y ⟨p, hp, hn⟩
  obtain ⟨q, rfl⟩ := Y.S.action.surjective y
  have hs := A.N.strong_of_related (p := p) hp
  exact h ⟨⟨q, Y.E.regular_of_strong A.N hs⟩, hs⟩ p ⟨hs, p.property, hp⟩ hn

private theorem closed_strong_cover {C : Set (rationalPoints Y.H)} (hc : IsCompact C)
    (hs : C ⊆ A.N.strongLocus) : ∃ D : Set (rationalPoints Y.H),
      IsClosed D ∧ D ⊆ A.N.strongLocus ∧ ∀ y, (∃ g, (rationalTwist Y.θ).conj g y ∈ C) → y ∈ D := by
  refine ⟨RegularSlice.saturation Y.θ C, RegularSlice.isClosed_saturation
    Y.E.downstairs.isConnectedReductive Y.E.innerDown.finiteGeometricOuterOrder hc
    (fun _ h => A.regular_target (hs h)), ?_, ?_⟩
  · rintro _ ⟨q, hq, g, rfl⟩
    apply A.N.strong_conj g⁻¹
    rw [TwistedSpace.conj_inv_conj]
    exact hs hq
  · rintro y ⟨g, hg⟩
    exact ⟨_, hg, g⁻¹, TwistedSpace.conj_inv_conj _ _ _⟩

/-- All limits of norms over a compact regular source set remain strong. -/
theorem closure_normRegion {S : Set (rationalPoints X.G)} (hc : IsCompact S)
    (hr : ∀ p ∈ S, Nonempty (RegularModel X.α p)) :
    closure (A.N.normRegion S) ⊆ A.N.strongLocus := by
  obtain ⟨C, hC, hs, h⟩ := A.N.compact_regular X.D.finiteOrder X.D.reductive
    Y.E.downstairs.isConnectedReductive hc hr
  obtain ⟨D, hd, hds, hd'⟩ := A.closed_strong_cover hC hs
  refine Set.Subset.trans (closure_minimal ?_ hd) hds
  rintro y ⟨p, hp, hy⟩
  exact hd' y (h p hp y (A.N.strong_of_related (p := ⟨p, hr p hp⟩) hy) hy)

theorem closure_active_of_bounded {x : X.tests.Q} (hx : x ∈ A.boundedClasses) :
    closure (A.activeLocus x) ⊆ A.N.strongLocus := by
  obtain ⟨S, hc, hr, h⟩ := A.active_subset_normRegion hx
  exact (closure_mono h).trans (A.closure_normRegion hc hr)

/-- A singular limiting pair has irregular source as well as non-strong target. -/
theorem irregular_of_singular {z : rationalPoints X.G × rationalPoints Y.H}
    (hz : z ∈ A.singularPairs) : ¬ Nonempty (RegularModel X.α z.1) := by
  rintro ⟨m⟩
  obtain ⟨C, hC, hs, h⟩ := A.N.compact_near X.D.finiteOrder X.D.reductive
    Y.E.downstairs.isConnectedReductive m
  obtain ⟨D, hd, hds, hd'⟩ := A.closed_strong_cover hC hs
  apply mem_closure_iff_frequently.mp hz.1
  filter_upwards [continuousAt_fst.eventually h,
    continuousAt_snd.eventually (hd.isOpen_compl.eventually_mem (show z.2 ∈ Dᶜ from
      fun h' => hz.2 (hds h')))] with w hw hw'
  exact fun h' => hw' (hd' w.2 (hw w.2
    (A.N.strong_of_related (p := ⟨w.1, h'.1⟩) h'.2) h'.2))

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
