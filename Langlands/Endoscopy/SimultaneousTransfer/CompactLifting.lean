import Langlands.Endoscopy.SimultaneousTransfer.ActiveBoundary

/-! # Compact regular source sets above compact sets of rational matches -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison HarmonicAnalysis QuotientIntegration StableRepresentatives
open scoped PointInstances
open private RegularSlice.project_mem from Langlands.Endoscopy.SimultaneousTransfer.StableIntegrand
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

/-- The non-strong limit points of the active locus in the base target. -/
def activeBoundary (x : X.tests.Q) : Set (rationalPoints Y.H) :=
  closure (A.activeLocus x) \ A.N.strongLocus

theorem normRegion_geometric {S : Set (rationalPoints X.G)} {y z : rationalPoints Y.H}
    (hy : y ∈ A.N.normRegion S) (h : geometricConjugate Y.θ y z) : z ∈ A.N.normRegion S := by
  obtain ⟨p, hp, t, a, b, ha, hb⟩ := hy
  obtain ⟨v, hv⟩ := h
  exact ⟨p, hp, t, a, b * v, ha, by rw [TwistedSpace.conj_mul, hb, hv]⟩

variable [CharZero F]

namespace NormLift
variable {A} {δ : Regular Y.φ} {p : Regular X.α} (L : A.NormLift δ p)
include L

private theorem compact_source : ∃ S : Set (rationalPoints X.G), IsCompact S ∧
    (∀ q ∈ S, Nonempty (RegularModel X.α q)) ∧
    ∀ᶠ v in 𝓝 (1 : neutralPoints (Y.S.projection δ).i),
      v.val * Y.E.project δ.val ∈ A.N.normRegion S := by
  let : LocallyCompactSpace (neutralPoints (Y.S.projection δ).i) :=
    (Y.S.measures δ).closed.locallyCompactSpace
  obtain ⟨U, hu, hsub, hc⟩ := local_compact_nhds
    (inter_mem (L.e.open_target.mem_nhds L.mem) L.matched_target)
  let f := fun v => (L.e.symm v).val * p.val
  have hf : ContinuousOn f U :=
    (continuous_subtype_val.comp_continuousOn
      (L.e.continuousOn_symm.mono (hsub.trans Set.inter_subset_left))).mul continuousOn_const
  have hr : ∀ v ∈ U, A.N.Related (v.val * Y.E.project δ.val) (f v) := by
    intro v hv
    obtain ⟨a, b, t, _, ha, hb, _⟩ := L.translate v (hsub hv).1 v (hsub hv).1
    exact ⟨t, a, b, ha, hb⟩
  refine ⟨f '' U, hc.image_of_continuousOn hf, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact A.N.model_of_strong_related (A.matched_strong (hsub hv).2) (hr v hv)
  · filter_upwards [hu] with v hv
    exact ⟨_, ⟨v, hv, rfl⟩, hr v hv⟩

theorem normRegion_nhds : ∃ S : Set (rationalPoints X.G), IsCompact S ∧
    (∀ q ∈ S, Nonempty (RegularModel X.α q)) ∧ A.N.normRegion S ∈ 𝓝 (Y.E.project δ.val) := by
  obtain ⟨S, hc, hr, hs⟩ := L.compact_source
  rw [nhds_subtype] at hs
  obtain ⟨U, hu, hU⟩ := hs
  have hslice : ∀ᶠ q in 𝓝 δ.val,
      q * δ.val⁻¹ ∈ (rationalTwist Y.φ).centralizer δ.val → Y.E.project q ∈ A.N.normRegion S := by
    have hc' : Continuous (fun q => Y.E.project q * (Y.E.project δ.val)⁻¹) :=
      Y.E.continuous_project.mul continuous_const
    have ht := hc'.tendsto δ.val
    rw [mul_inv_cancel] at ht
    filter_upwards [ht hu] with q hq
    intro hm
    have hv := RegularSlice.project_mem (Y.S.projection δ) _ hm
    rw [map_mul, map_inv] at hv
    have he : Y.E.project q * (Y.E.project δ.val)⁻¹ * Y.E.project δ.val ∈ A.N.normRegion S :=
      @hU ⟨_, hv⟩ hq
    rwa [inv_mul_cancel_right] at he
  have hJ := Y.E.upstairs.isConnectedReductive
  have : IsAffineHom Y.J.X.hom := hJ.isAffineHom
  have h := RegularSlice.near hJ Y.E.innerUp δ hslice
  refine ⟨S, hc, hr, Filter.mem_of_superset (Y.E.isOpenMap_project.image_mem_nhds h) ?_⟩
  rintro _ ⟨x, ⟨q, hq, hs', g, hg⟩, rfl⟩
  apply A.normRegion_geometric (hq hs') (Y.E.geometric_project _)
  apply (geometricConjugate_iff _ _ _).mpr
  refine ⟨rationalExtend F (AlgebraicClosure F) Y.J g, ?_⟩
  rw [← conj_ext, hg]

end NormLift

/-- A compact subset of the matched locus lies in the norm region of a
compact regular source set, even in the interior of that region. -/
theorem compact_lifting {K : Set (rationalPoints Y.H)} (hc : IsCompact K)
    (hm : K ⊆ A.matchedLocus) : ∃ S : Set (rationalPoints X.G), IsCompact S ∧
      (∀ q ∈ S, Nonempty (RegularModel X.α q)) ∧ K ⊆ interior (A.N.normRegion S) := by
  have h : ∀ x : K, ∃ S : Set (rationalPoints X.G), IsCompact S ∧
      (∀ q ∈ S, Nonempty (RegularModel X.α q)) ∧ A.N.normRegion S ∈ 𝓝 x.val := by
    rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hm hx
    obtain ⟨y, rfl⟩ := Y.S.action.surjective x
    have hs := A.N.strong_of_related (p := p) hp
    let δ : Regular Y.φ := ⟨y, Y.E.regular_of_strong A.N hs⟩
    obtain ⟨L⟩ := A.normLift δ p ⟨hs, p.property, hp⟩
    exact L.normRegion_nhds
  choose S hC hR hU using h
  obtain ⟨t, ht⟩ := hc.elim_nhds_subcover'
    (fun x hx => interior (A.N.normRegion (S ⟨x, hx⟩)))
    (fun x hx => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hU ⟨x, hx⟩)))
  refine ⟨_, isCompact_iUnion (fun i : t => hC i.val), ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    exact hR i.val q hi
  · intro x hx
    obtain ⟨i, hi, hb⟩ := Set.mem_iUnion₂.mp (ht hx)
    refine interior_mono ?_ hb
    rintro y ⟨p, hp, hy⟩
    exact ⟨p, Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩, hy⟩

/-- Any active projected point admits a regular matching pair over the
actual nonzero set of any source representative. -/
theorem active_pair (f : SchwartzBruhat (rationalPoints X.G)) {y : rationalPoints Y.H}
    (hy : y ∈ A.activeLocus (X.tests.classOf f)) :
    ∃ p, f p ≠ 0 ∧ (p, y) ∈ A.regularPairs := by
  obtain ⟨i, hi, hn⟩ := hy
  have hs := A.N.strong_of_related (p := i) hi
  by_contra h
  apply hn
  have hz : weightedOrbit (rationalTwist X.α) i.val (X.D.le i) X.D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext t
      induction t using Quotient.inductionOn with
      | _ a =>
        rw [descend_mk]
        have he : f ((rationalTwist X.α).conj a i.val) = 0 := by
          by_contra h'
          have hr := NormData.Related.source_of_conj hi (TwistedSpace.conj_inv_conj _ a i.val)
          exact h ⟨_, h', A.N.model_of_strong_related hs hr, hr⟩
        rw [he, mul_zero]
        rfl
    · rfl
  change sqrtDiscriminant X.α i.val * orbital (rationalTwist X.α) i.val
    (X.D.le i) (X.D.neutral i) X.D.ω f = 0
  simp [orbital, hz]

/-- Boundedness can be tested entirely on the target, including at limits
in the full target group. -/
theorem boundedClasses_iff (x : X.tests.Q) : x ∈ A.boundedClasses ↔
    closure (A.activeLocus x) ⊆ A.N.strongLocus := by
  refine ⟨A.closure_active_of_bounded, ?_⟩
  obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
  let g : SchwartzBruhat (rationalPoints X.G) := f
  let u := X.tests.classOf g
  intro h
  have hmat : closure (A.activeLocus u) ⊆ A.matchedLocus := fun _ hy =>
    A.matched_of_mem_closure (closure_mono (A.active_subset_matched u) hy) (h hy)
  obtain ⟨K, hk, hb⟩ := A.boundedNorm (tsupport g) g.hasCompactSupport
  obtain ⟨S, hc, hr, hS⟩ := A.compact_lifting
    (hk.inter_right (isClosed_closure (s := A.activeLocus u))) (Set.inter_subset_right.trans hmat)
  refine ⟨S, hc, hr, ?_⟩
  intro d i hi hn
  have ha : Y.E.project d.val.val ∈ A.activeLocus u := ⟨i, hi.2.2, hn⟩
  obtain ⟨q, hq, _, hrel⟩ := A.active_pair g ha
  obtain ⟨y, hy, he⟩ := hb q (subset_tsupport _ hq) _ d.property hrel
  exact A.normRegion_geometric (interior_subset (hS ⟨hy, subset_closure (A.active_geometric ha he)⟩))
    (geometricConjugate.symm he)

/-- The source point in an active pair can be retained at limits, with
pair membership replaced by membership in the closure. -/
theorem closure_active_pair (f : SchwartzBruhat (rationalPoints X.G)) {y : rationalPoints Y.H}
    (hy : y ∈ closure (A.activeLocus (X.tests.classOf f))) :
    ∃ p, f p ≠ 0 ∧ (p, y) ∈ closure A.regularPairs := by
  have hc : IsClosed (Function.support f) :=
    isClosed_compl_iff.mpr (f.locallyConstant.isClopen_fiber 0).isOpen
  have hs : IsCompact (Function.support f) :=
    (show IsCompact (tsupport f) from f.hasCompactSupport).of_isClosed_subset hc (subset_tsupport f)
  by_contra h
  have hdis : Function.support f ×ˢ {y} ⊆ (closure A.regularPairs)ᶜ := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩ hz
    change w = y at hw
    exact h ⟨p, hp, hw ▸ hz⟩
  obtain ⟨U, V, _, hv, hu, hy', he⟩ := generalized_tube_lemma hs
    isCompact_singleton isClosed_closure.isOpen_compl hdis
  apply mem_closure_iff_frequently.mp hy
  filter_upwards [hv.mem_nhds (hy' rfl)] with z hz
  intro ha
  obtain ⟨p, hp, hr⟩ := A.active_pair f ha
  exact he (Set.mk_mem_prod (hu hp) hz) (subset_closure hr)

theorem activeBoundary_eq_empty_iff (x : X.tests.Q) :
    A.activeBoundary x = ∅ ↔ x ∈ A.boundedClasses := by
  rw [activeBoundary, Set.sdiff_eq_empty, A.boundedClasses_iff]

theorem activeBoundary_eq (x : X.tests.Q) :
    A.activeBoundary x = closure (A.activeLocus x) ∩ frontier A.matchedLocus := by
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    exact ⟨hy, closure_mono (A.active_subset_matched x) hy,
      fun h => hn (A.matched_strong (interior_subset h))⟩
  exact fun h => ⟨h.1, A.frontier_not_strong h.2⟩

theorem isClosed_activeBoundary (x : X.tests.Q) : IsClosed (A.activeBoundary x) := by
  rw [A.activeBoundary_eq]
  exact isClosed_closure.inter isClosed_frontier

theorem activeBoundary_pair (f : SchwartzBruhat (rationalPoints X.G)) {y : rationalPoints Y.H}
    (hy : y ∈ A.activeBoundary (X.tests.classOf f)) : ∃ p, f p ≠ 0 ∧ (p, y) ∈ A.singularPairs := by
  obtain ⟨p, hp, hr⟩ := A.closure_active_pair f hy.1
  exact ⟨p, hp, hr, hy.2⟩

theorem bounded_of_vanish (f : SchwartzBruhat (rationalPoints X.G))
    (hz : ∀ z ∈ A.singularPairs, f z.1 = 0) : X.tests.classOf f ∈ A.boundedClasses := by
  apply (A.activeBoundary_eq_empty_iff _).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨p, hp, hr⟩ := A.activeBoundary_pair f hy
  exact hp (hz (p, y) hr)

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
