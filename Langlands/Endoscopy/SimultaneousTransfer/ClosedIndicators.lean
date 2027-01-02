import Langlands.Endoscopy.SimultaneousTransfer.TestConjugation
import Langlands.Endoscopy.SimultaneousTransfer.OrbitSpecialization
import Langlands.Endoscopy.SimultaneousTransfer.TransportCriterion
import Langlands.Endoscopy.SimultaneousTransfer.SliceTranslation

/-! # Singular indicator tests at closed rational orbits -/
noncomputable section
universe u v w v' z z'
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
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LocalMatching
variable {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y)

/-- Test only neighborhoods of singular points whose rational twisted orbit is closed.
Agreement of a representative with the indicator is required on the entire singular set. -/
def ClosedIndicators : Prop :=
  ∀ p ∈ A.singularSources, IsClosed (RationalOrbit.orbit X.α p) →
    ∃ U ∈ 𝓝 p, ∀ V : Set (rationalPoints X.G), IsClopen V → IsCompact V → p ∈ V → V ⊆ U →
      ∃ f ∈ A.solvableTests, ∀ x ∈ A.singularSources, f x = V.indicator (fun _ => (1 : ℂ)) x

/-- Every clopen subset of a sufficiently small compact clopen neighborhood can be tested,
including those which miss the center. -/
theorem ClosedIndicators.patch {A : LocalMatching X Y} (h : A.ClosedIndicators)
    {p : rationalPoints X.G} (hp : p ∈ A.singularSources) (hc : IsClosed (RationalOrbit.orbit X.α p)) :
    ∃ U : Set (rationalPoints X.G), IsOpen U ∧ p ∈ U ∧
      ∀ V : Set (rationalPoints X.G), IsClopen V → V ⊆ U →
        ∃ f ∈ A.solvableTests, ∀ x ∈ A.singularSources, f x = V.indicator (fun _ => (1 : ℂ)) x := by
  let : TotallyDisconnectedSpace (rationalPoints X.G) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPoint_totallyDisconnectedSpace_of_localField F X.G.X
  obtain ⟨W, hw, test⟩ := h p hp hc
  obtain ⟨K, hk, hpk, hkw⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hw)
  obtain ⟨U, hu, hpu, huk⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hpk
  have hcu := hk.of_isClosed_subset hu.isClosed (huk.trans interior_subset)
  have huw : U ⊆ W := huk.trans (interior_subset.trans (hkw.trans interior_subset))
  refine ⟨U, hu.isOpen, hpu, ?_⟩
  intro V hv hvu
  by_cases hpv : p ∈ V
  · exact test V hv (hcu.of_isClosed_subset hv.isClosed hvu) hpv (hvu.trans huw)
  obtain ⟨a, ha, ea⟩ := test U hu hcu hpu huw
  obtain ⟨b, hb, eb⟩ := test (U \ V) (hu.diff hv)
    (hcu.of_isClosed_subset (hu.diff hv).isClosed Set.sdiff_subset) ⟨hpu, hpv⟩ (Set.sdiff_subset.trans huw)
  refine ⟨a - b, A.solvableTests.sub_mem ha hb, ?_⟩
  intro x hx
  change a x - b x = _
  rw [ea x hx, eb x hx]
  by_cases h' : x ∈ V
  · simp [Set.indicator, h', hvu h']
  · by_cases h'' : x ∈ U <;> simp [Set.indicator, h', h'']

variable [CharZero F]

theorem indicators_iff_closed :
    LocalIndicators A.singularSources (· ∈ A.solvableTests) ↔ A.ClosedIndicators := by
  constructor
  · intro h p hp _
    obtain ⟨U, hu, test⟩ := h p hp
    refine ⟨U, hu, ?_⟩
    intro V hv hc hpv hvu
    obtain ⟨a, ea, ha⟩ := test V hv hc hpv hvu
    exact ⟨a, ha, ea⟩
  intro h p hp
  obtain ⟨q, hq, hc⟩ := RationalOrbit.exists_closed X.α X.D.reductive p
  have hqs : q ∈ A.singularSources := by
    refine closure_minimal ?_ A.isClosed_singularSources hq
    rintro _ ⟨g, rfl⟩
    exact A.singularSources_conj hp g
  obtain ⟨U, hu, hqu, test⟩ := h.patch hqs hc
  obtain ⟨_, hy, g, rfl⟩ := mem_closure_iff.mp hq U hu hqu
  let e := X.conjugation g
  refine ⟨e ⁻¹' U, (hu.preimage e.continuous).mem_nhds hy, ?_⟩
  intro V hv _ _ hvu
  have he : IsClopen (e '' V) := ⟨e.isClosedMap _ hv.isClosed, e.isOpenMap _ hv.isOpen⟩
  obtain ⟨a, ha, ea⟩ := test _ he (Set.image_subset_iff.mpr hvu)
  refine ⟨X.pullConj g a, ?_, A.solvable_pullConj g ha⟩
  intro x hx
  change a (e x) = _
  rw [ea (e x) (A.singularSources_conj hx g)]
  by_cases hvx : x ∈ V
  · rw [Set.indicator_of_mem (Set.mem_image_of_mem e hvx), Set.indicator_of_mem hvx]
  have hn : e x ∉ e '' V := by
    rintro ⟨y, hy, heq⟩
    exact hvx (e.injective heq ▸ hy)
  rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hvx]

theorem existsMatches_iff_closed (var : A.SliceVariation) :
    A.rows.ExistsMatches ↔ A.ClosedIndicators :=
  (A.existsMatches_iff_indicators var).trans A.indicators_iff_closed

end LocalMatching

namespace LocalFamily.Transitions.TransportPatches
variable [CharZero F] {Z : LocalFamily.{u,w} F} {D : Z.Transitions.{u,v,w}}
  (B : D.TransportPatches.{u,v,w,v',z,z'})
local notation "d" => normDensity.laws.toDescentLaws

theorem nonarchimedean_iff_closed (lower : ∀ p ∈ B.grading.reps, ∀ i : Z.pairFiber p,
    (Z.lower p i.val i.property).SliceVariation) (var : ∀ e, (Z.main e).SliceVariation) :
    NonarchimedeanStatement (D.family.diagram d) (D.family.rows d) ↔
      ∀ e, (Z.main e).ClosedIndicators :=
  (B.nonarchimedean_iff lower var).trans (forall_congr' fun e => (Z.main e).indicators_iff_closed)

theorem nonarchimedean_iff_closed_of_translation
    (lower : ∀ p ∈ B.grading.reps, ∀ i : Z.pairFiber p, ∀ x,
      Nonempty ((Z.lower p i.val i.property).SliceTranslation x))
    (top : ∀ e x, Nonempty ((Z.main e).SliceTranslation x)) :
    NonarchimedeanStatement (D.family.diagram d) (D.family.rows d) ↔
      ∀ e, (Z.main e).ClosedIndicators :=
  B.nonarchimedean_iff_closed (fun p hp i =>
    (Z.lower p i.val i.property).sliceVariation_of_translation (lower p hp i))
    (fun e => (Z.main e).sliceVariation_of_translation (top e))

end LocalFamily.Transitions.TransportPatches
end Langlands.Endoscopy.SimultaneousTransfer
