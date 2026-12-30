import Langlands.Endoscopy.SimultaneousTransfer.BoundaryTransfer

/-! # Singular limits of rational matching pairs -/
noncomputable section
universe u v z
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
open Langlands.GroupScheme HarmonicAnalysis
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
  (A : LocalMatching X Y)

/-- Rational pairs before passage to conjugacy classes or auxiliary lifts. -/
def regularPairs : Set (rationalPoints X.G × rationalPoints Y.H) :=
  {z | Nonempty (RegularModel X.α z.1) ∧ A.N.Related z.2 z.1}

/-- Limits of rational pairs with target outside the strong norm locus. -/
def singularPairs : Set (rationalPoints X.G × rationalPoints Y.H) :=
  {z | z ∈ closure A.regularPairs ∧ ¬ A.N.Strong z.2}

variable [CharZero F]

/-- The strong points in the closure still have a rational match. -/
theorem matched_of_mem_closure {x : rationalPoints Y.H} (hx : x ∈ closure A.matchedLocus)
    (hs : A.N.Strong x) : x ∈ A.matchedLocus := by
  obtain ⟨y, rfl⟩ := Y.S.action.surjective x
  let W := Y.E.project ⁻¹' A.N.strongLocus
  let r : W → A.N.rows Y.E := fun z =>
    ⟨⟨z.val, Y.E.regular_of_strong A.N z.property⟩, z.property⟩
  have hr : Continuous r := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hm : (⟨y, hs⟩ : W) ∈ r ⁻¹' A.matchedRows := by
    apply closure_minimal (Set.Subset.refl _) (A.isClosed_matchedRows.preimage hr)
    apply closure_subtype.mpr
    have hu : y ∈ closure (Y.E.project ⁻¹' A.matchedLocus) :=
      Y.E.isOpenMap_project.preimage_closure_subset_closure_preimage
        (show y ∈ Y.E.project ⁻¹' closure A.matchedLocus from hx)
    apply closure_mono _ hu
    rintro z ⟨p, hp⟩
    have hz : z ∈ W := A.N.strong_of_related (p := p) hp
    exact ⟨⟨z, hz⟩, ⟨p.val, hz, p.property, hp⟩, rfl⟩
  obtain ⟨p, hp⟩ := hm
  exact ⟨⟨p, hp.2.1⟩, hp.2.2⟩

theorem frontier_not_strong {x : rationalPoints Y.H} (hx : x ∈ frontier A.matchedLocus) :
    ¬ A.N.Strong x := fun hs => hx.2 (A.isOpen_matchedLocus.interior_eq.symm ▸
      A.matched_of_mem_closure hx.1 hs)

theorem singularPairs_eq : A.singularPairs =
    closure A.regularPairs ∩ Prod.snd ⁻¹' frontier A.matchedLocus := by
  ext z
  constructor
  · rintro ⟨hz, hs⟩
    refine ⟨hz, ?_, fun h => hs (A.matched_strong (interior_subset h))⟩
    have hm : Set.MapsTo Prod.snd A.regularPairs A.matchedLocus :=
      fun w hw => ⟨⟨w.1, hw.1⟩, hw.2⟩
    exact hm.closure continuous_snd hz
  exact fun h => ⟨h.1, A.frontier_not_strong h.2⟩

theorem isClosed_singularPairs : IsClosed A.singularPairs := by
  rw [A.singularPairs_eq]
  exact isClosed_closure.inter (isClosed_frontier.preimage continuous_snd)

variable {A}

/-- Track the source point at which the test is nonzero along with the compact
representative of the projected class. -/
theorem BoundedNorm.support_pairs (h : A.BoundedNorm) (f : SchwartzBruhat (rationalPoints X.G)) :
    ∃ L : Set (rationalPoints X.G × rationalPoints Y.H), IsCompact L ∧ L ⊆ closure A.regularPairs ∧
      (∀ z ∈ L, f z.1 ≠ 0) ∧ ∀ d : A.N.rows Y.E, A.rows.row d f ≠ 0 →
        ∃ z ∈ L, z.2 ∈ Y.projectedClass d.val := by
  let S := Function.support f
  have hc : IsClosed S := isOpen_compl_iff.mp (by
    simpa only [S, Function.support, Set.compl_ofPred, not_not, Set.preimage_ofPred_eq] using
      f.locallyConstant {t | t = 0})
  have hs : IsCompact S := (show IsCompact (tsupport f) from f.hasCompactSupport).of_isClosed_subset
    hc (subset_tsupport f)
  obtain ⟨K, hk, hb⟩ := h S hs
  refine ⟨(S ×ˢ K) ∩ closure A.regularPairs, (hs.prod hk).inter_right isClosed_closure,
    Set.inter_subset_right, fun _ hz => hz.1.1, ?_⟩
  intro d hd
  obtain ⟨p, hp, hr⟩ := A.supported_match f d hd
  obtain ⟨y, hy, he⟩ := hb p hp _ d.property hr
  refine ⟨(p, y), ⟨⟨hp, hy⟩, subset_closure ⟨A.N.model_of_strong_related d.property hr, ?_⟩⟩,
    (A.mem_projectedClass d y).mpr he⟩
  obtain ⟨t, a, b, ha, hb⟩ := hr
  obtain ⟨w, hw⟩ := he
  exact ⟨t, a, b * w, ha, by rw [TwistedSpace.conj_mul, hb, hw]⟩

/-- If the source test vanishes at every singular limit pair, there is a
transfer supported over the strong locus, without any common parameter map. -/
theorem transfer_of_vanish (var : A.SliceVariation) (bound : A.BoundedNorm)
    (f : SchwartzBruhat (rationalPoints X.G)) (hz : ∀ z ∈ A.singularPairs, f z.1 = 0) :
    ∃ g : Y.tests.Test, (∀ y, g.val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus) ∧
      ∀ d : A.N.rows Y.E, Y.tests.orbital d.val g = A.rows.row d f := by
  obtain ⟨L, hl, hcl, hn, meet⟩ := bound.support_pairs f
  apply A.transfer_compact f var
  apply A.compactRows_of_projected _ (hl.image continuous_snd)
  · rintro _ ⟨z, h, rfl⟩
    by_contra hs
    exact hn z h (hz z ⟨hcl h, hs⟩)
  intro d hd
  obtain ⟨z, h, he⟩ := meet d hd
  exact ⟨_, ⟨z, h, rfl⟩, he⟩

namespace Parameters
variable {T : Type z} [TopologicalSpace T] (C : A.Parameters T) [T2Space T]

theorem value_limit {z : rationalPoints X.G × rationalPoints Y.H}
    (hz : z ∈ closure A.regularPairs) : C.source.value z.1 = C.target.value z.2 := by
  have eq : Set.EqOn (C.source.value ∘ Prod.fst) (C.target.value ∘ Prod.snd) A.regularPairs := by
    rintro ⟨p, x⟩ ⟨hp, hr⟩
    obtain ⟨y, rfl⟩ := Y.S.action.surjective x
    have hs := A.N.strong_of_related (p := ⟨p, hp⟩) hr
    exact C.matching ⟨⟨y, Y.E.regular_of_strong A.N hs⟩, hs⟩ ⟨p, hp⟩ ⟨hs, hp, hr⟩
  exact eq.closure (C.source.continuous.comp continuous_fst)
    (C.target.continuous.comp continuous_snd) hz

/-- Only parameters reached by a joint limit of rational matching pairs
with nonstrong target require descent. -/
def pairBoundary : Set T := (C.target.value ∘ Prod.snd) '' A.singularPairs

omit [T2Space T] in
theorem pairBoundary_subset : C.pairBoundary ⊆ C.boundary := by
  rintro _ ⟨z, hz, rfl⟩
  rw [A.singularPairs_eq] at hz
  exact ⟨_, hz.2, rfl⟩

theorem pairBoundary_source :
    C.pairBoundary = (C.source.value ∘ Prod.fst) '' A.singularPairs :=
  Set.image_congr fun _ hz => (C.value_limit hz.1).symm

variable [ZeroDimensionalSpace T]

theorem germs_of_pairs (var : A.SliceVariation) (bound : A.BoundedNorm)
    (desc : ∀ a ∈ C.pairBoundary, ∃ D : ForwardDescent.{u,v} (X := X) (Y := Y), D.Covers C a) :
    C.Germs := by
  classical
  intro f a
  by_cases ha : a ∈ C.pairBoundary
  · obtain ⟨D, hd⟩ := desc a ha
    exact D.solve hd f
  obtain ⟨L, hl, hcl, _, meet⟩ := bound.support_pairs f
  let t : rationalPoints X.G × rationalPoints Y.H → T := C.target.value ∘ Prod.snd
  have ht : Continuous t := C.target.continuous.comp continuous_snd
  have hc := ((hl.inter_right A.isClosed_singularPairs).image ht).isClosed
  obtain ⟨U, hu, hU, sub⟩ := exists_isClopen_mem_of_isOpen hc.isOpen_compl
    (show a ∉ t '' (L ∩ A.singularPairs) from fun h => ha (Set.image_mono Set.inter_subset_right h))
  have hk : A.CompactRows ((C.source.pull hu).cut f) := by
    apply A.compactRows_of_projected _
      ((hl.inter_right (hu.isClosed.preimage ht)).image continuous_snd)
    · rintro _ ⟨z, ⟨hz, hv⟩, rfl⟩
      by_contra hs
      exact sub hv ⟨z, ⟨hz, hcl hz, hs⟩, rfl⟩
    intro d hd
    rw [C.row_cut] at hd
    split at hd
    · next hv =>
      obtain ⟨z, hz, he⟩ := meet d hd
      have h : C.target.value z.2 ∈ U := by rwa [C.value_projected he]
      exact ⟨_, ⟨z, ⟨hz, h⟩, rfl⟩, he⟩
    exact (hd rfl).elim
  obtain ⟨g, _, hg⟩ := A.transfer_compact _ var hk
  refine ⟨U, hU, hu.isOpen, g, fun d hd => ?_⟩
  rw [hg, C.row_cut, ite_eq_left hd]

end Parameters

end Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
