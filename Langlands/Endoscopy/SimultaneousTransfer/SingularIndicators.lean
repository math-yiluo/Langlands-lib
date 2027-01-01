import Langlands.Endoscopy.SimultaneousTransfer.SingularSources
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.Representation.RankinSelberg.UniformFiniteFunctionMellinConvergenceProof

/-! # Testing transfer on small indicators at singular sources -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

section
variable {T : Type u} [TopologicalSpace T]

/-- Locally at each point of a set, every sufficiently small compact clopen
neighborhood has an indicator on the set represented by a test satisfying `P`. -/
def LocalIndicators (S : Set T) (P : SchwartzBruhat T → Prop) : Prop :=
  ∀ p ∈ S, ∃ U ∈ 𝓝 p, ∀ V : Set T, IsClopen V → IsCompact V → p ∈ V → V ⊆ U →
    ∃ g : SchwartzBruhat T, (∀ x ∈ S, g x = V.indicator (fun _ => (1 : ℂ)) x) ∧ P g

variable [ZeroDimensionalSpace T]

theorem LocalIndicators.all {S : Set T} (hs : IsClosed S) (B : Submodule ℂ (SchwartzBruhat T))
    (hz : ∀ f : SchwartzBruhat T, (∀ p ∈ S, f p = 0) → f ∈ B)
    (h : LocalIndicators S (· ∈ B)) (f : SchwartzBruhat T) : f ∈ B := by
  have hc : IsCompact (Function.support f) := by
    rw [← SchwartzBruhat.tsupport_eq_support]
    exact f.hasCompactSupport
  let P := fun s : Set T => ∃ U : Set T, IsClopen U ∧ s ⊆ U ∧
    ∀ V : Set T, IsClopen V → V ⊆ U → ∃ g ∈ B, ∀ x ∈ S, g x = V.indicator f x
  suffices hp : P (Function.support f ∩ S) by
    obtain ⟨U, hu, hU, H⟩ := hp
    obtain ⟨g, hg, he⟩ := H U hu Set.Subset.rfl
    have hv : f - g ∈ B := by
      apply hz
      intro x hx
      change f x - g x = 0
      rw [he x hx, sub_eq_zero]
      by_cases h' : f x = 0
      · simp [Set.indicator, h']
      · rw [Set.indicator_of_mem (hU ⟨h', hx⟩)]
    exact (sub_add_cancel f g) ▸ B.add_mem hv hg
  refine (hc.inter_right hs).induction_on (p := P) ?_ ?_ ?_ ?_
  · refine ⟨∅, isClopen_empty, Set.Subset.rfl, ?_⟩
    intro V _ hv
    refine ⟨0, B.zero_mem, fun x _ => ?_⟩
    rw [Set.indicator_of_notMem (show x ∉ V from fun hx => hv hx)]
    rfl
  · rintro s t hst ⟨U, hu, ht, hU⟩
    exact ⟨U, hu, hst.trans ht, hU⟩
  · rintro s t ⟨U, hu, hs', hU⟩ ⟨W, hw, ht, hW⟩
    refine ⟨U ∪ W, hu.union hw, Set.union_subset_union hs' ht, ?_⟩
    intro V hv hV
    obtain ⟨a, ha, ea⟩ := hU (V ∩ U) (hv.inter hu) Set.inter_subset_right
    obtain ⟨b, hb, eb⟩ := hW (V \ U) (hv.diff hu)
      (fun _ hx => (hV hx.1).resolve_left hx.2)
    refine ⟨a + b, B.add_mem ha hb, ?_⟩
    intro x hx
    change a x + b x = _
    rw [ea x hx, eb x hx]
    by_cases h' : x ∈ U <;> by_cases h'' : x ∈ V <;> simp [Set.indicator, h', h'']
  · intro p hp
    obtain ⟨W, hw, hW⟩ := h p hp.2
    obtain ⟨U, hu, hpU, hU⟩ := exists_isClopen_mem_of_isOpen
      (isOpen_interior.inter (f.locallyConstant.isClopen_fiber (f p)).isOpen)
      ⟨mem_interior_iff_mem_nhds.mpr hw, rfl⟩
    have hw' : U ⊆ W := hU.trans (Set.inter_subset_left.trans interior_subset)
    have he : ∀ x ∈ U, f x = f p := fun _ hx => (hU hx).2
    have hcu : IsCompact U := hc.of_isClosed_subset hu.isClosed
      (fun x hx => show f x ≠ 0 from (he x hx).symm ▸ (show f p ≠ 0 from hp.1))
    have hV : ∀ V : Set T, IsClopen V → p ∈ V → V ⊆ U →
        ∃ g ∈ B, ∀ x ∈ S, g x = V.indicator f x := by
      intro V hv hpv hvu
      obtain ⟨g, eg, hg⟩ := hW V hv (hcu.of_isClosed_subset hv.isClosed hvu) hpv (hvu.trans hw')
      refine ⟨f p • g, B.smul_mem _ hg, ?_⟩
      intro x hx
      change f p * g x = _
      rw [eg x hx]
      by_cases hvx : x ∈ V
      · rw [Set.indicator_of_mem hvx, Set.indicator_of_mem hvx, he x (hvu hvx), mul_one]
      · rw [Set.indicator_of_notMem hvx, Set.indicator_of_notMem hvx, mul_zero]
    refine ⟨U, mem_nhdsWithin_of_mem_nhds (hu.isOpen.mem_nhds hpU), U, hu, Set.Subset.rfl, ?_⟩
    intro V hv hvu
    by_cases hpv : p ∈ V
    · exact hV V hv hpv hvu
    obtain ⟨a, ha, ea⟩ := hV U hu hpU Set.Subset.rfl
    obtain ⟨b, hb, eb⟩ := hV (U \ V) (hu.diff hv) ⟨hpU, hpv⟩ Set.sdiff_subset
    refine ⟨a - b, B.sub_mem ha hb, ?_⟩
    intro x hx
    change a x - b x = _
    rw [ea x hx, eb x hx]
    by_cases hvx : x ∈ V
    · simp [Set.indicator, hvx, hvu hvx]
    · by_cases hu' : x ∈ U <;> simp [Set.indicator, hvx, hu']

end

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- The space of individual source tests admitting a stable match. -/
def solvableTests : Submodule ℂ (SchwartzBruhat (rationalPoints X.G)) where
  carrier := {f | ∃ y, A.rows.Solves (X.tests.classOf f) y}
  zero_mem' := ⟨0, fun j => by rw [map_zero, map_zero, map_zero]⟩
  add_mem' := by
    rintro f g ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add]; exact hx.add hy⟩
  smul_mem' := by
    rintro a f ⟨x, hx⟩
    exact ⟨a • x, by rw [map_smul]; exact hx.smul a⟩

variable [CharZero F]

/-- Transfer for every source test reduces to individual matches of
representatives of small indicators on the closed singular source projection. -/
theorem existsMatches_iff_indicators (var : A.SliceVariation) :
    A.rows.ExistsMatches ↔ LocalIndicators A.singularSources (· ∈ A.solvableTests) := by
  constructor
  · intro h p _
    refine ⟨Set.univ, univ_mem, fun V hv hc _ _ => ?_⟩
    let test := RankinSelberg.UniformMellin.clopenIndicator V hc hv
    obtain ⟨g, hg⟩ := h test
    exact ⟨test, fun _ _ => rfl, _, (A.rows.solves_iff _ _).mpr hg⟩
  · intro h f
    let : TotallyDisconnectedSpace (rationalPoints X.G) :=
      Langlands.AlgebraicGeometry.PointTopology.rationalPoint_totallyDisconnectedSpace_of_localField F X.G.X
    have hz : ∀ g : SchwartzBruhat (rationalPoints X.G), (∀ p ∈ A.singularSources, g p = 0) →
        g ∈ A.solvableTests := by
      intro g hg
      obtain ⟨k, _, hk⟩ := A.transfer_compact g var (A.compactRows_of_bounded
        (A.bounded_of_vanish g (fun z hz => hg _ ⟨z, hz, rfl⟩)))
      exact ⟨_, (A.rows.solves_iff g k).mpr hk⟩
    obtain ⟨y, hy⟩ := h.all A.isClosed_singularSources A.solvableTests hz f
    obtain ⟨g, rfl⟩ := Y.tests.kernel.mkQ_surjective y
    exact ⟨g, (A.rows.solves_iff f g).mp hy⟩

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
