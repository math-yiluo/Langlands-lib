import Langlands.Endoscopy.SimultaneousTransfer.ActiveRows
import Langlands.Endoscopy.SimultaneousTransfer.FixedCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.DenseRestriction

/-! # Levi restriction under a regular bound on the matching source classes -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration StableRepresentatives
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y V : StableSpace F}
  (A : LocalMatching X Y)

/-- The projections of rows with any nonzero source term are norms of
points in a fixed compact regular source set. -/
def boundedClasses : Submodule ℂ X.tests.Q where
  carrier := {x | ∃ S : Set (rationalPoints X.G), IsCompact S ∧
    (∀ p ∈ S, Nonempty (RegularModel X.α p)) ∧ ∀ d : A.N.rows Y.E, ∀ p : Regular X.α,
      p.val ∈ A.N.locus Y.E d.val → X.tests.eval p x ≠ 0 →
        Y.E.project d.val.val ∈ A.N.normRegion S}
  zero_mem' := ⟨∅, isCompact_empty, by simp, fun _ p _ h => (h (map_zero _)).elim⟩
  add_mem' := by
    rintro x y ⟨S, hc, hr, hs⟩ ⟨T, hc', hr', ht⟩
    refine ⟨S ∪ T, hc.union hc', fun p hp => hp.elim (hr p) (hr' p), ?_⟩
    intro d p hp hn
    by_cases h : X.tests.eval p x = 0
    · rw [map_add, h, zero_add] at hn
      obtain ⟨q, hq, he⟩ := ht d p hp hn
      exact ⟨q, Or.inr hq, he⟩
    obtain ⟨q, hq, he⟩ := hs d p hp h
    exact ⟨q, Or.inl hq, he⟩
  smul_mem' := by
    rintro r x ⟨S, hc, hr, hs⟩
    refine ⟨S, hc, hr, fun d p hp hn => hs d p hp ?_⟩
    intro h
    exact hn (by rw [map_smul, h, smul_zero])

omit [CharZero F] in
theorem mem_boundedClasses (f : SchwartzBruhat (rationalPoints X.G))
    (hf : ∀ p, f p ≠ 0 → Nonempty (RegularModel X.α p)) :
    X.tests.classOf f ∈ A.boundedClasses := by
  have hc : IsClosed (Function.support f) :=
    isClosed_compl_iff.mpr (f.locallyConstant.isClopen_fiber 0).isOpen
  have hs : IsCompact (Function.support f) :=
    (show IsCompact (tsupport f) from f.hasCompactSupport).of_isClosed_subset hc (subset_tsupport f)
  refine ⟨_, hs, hf, ?_⟩
  intro d i hi hn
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
          exact h ⟨_, h', NormData.Related.source_of_conj hi.2.2 (TwistedSpace.conj_inv_conj _ _ _)⟩
        rw [he, mul_zero]
        rfl
    · rfl
  change sqrtDiscriminant X.α i.val * orbital (rationalTwist X.α) i.val
    (X.D.le i) (X.D.neutral i) X.D.ω f = 0
  simp [orbital, hz]

theorem compactRows_of_bounded {f : X.tests.Test} (hf : X.tests.classOf f ∈ A.boundedClasses) :
    A.CompactRows f := by
  obtain ⟨S, hc, hr, hs⟩ := hf
  obtain ⟨C, hC, hS, hB⟩ := A.N.compact_regular X.D.finiteOrder X.D.reductive
    Y.E.downstairs.isConnectedReductive hc hr
  apply A.compactRows_of_projected f hC hS
  intro d hd
  obtain ⟨i, hi, hn⟩ := A.active_of_ne hd
  obtain ⟨p, hp, h⟩ := hs d i hi hn
  obtain ⟨g, hg⟩ := hB p hp _ d.property h
  exact ⟨_, hg, (A.mem_projectedClass d _).mpr
    ((geometricConjugate_iff Y.θ _ _).mpr ⟨_, (conj_ext Y.θ g _).symm⟩)⟩

variable (R : RowLaws.{u}) (D : LocalMatching M V) (L : SourceLevi X M) (W : TargetLevi Y V)
  (compat : LeviMatching.Compatible L.L W.W A.A D.A) {x : X.tests.Q} {y : Y.tests.Q}

include compat in
theorem restrict_at_strong (h : A.rows.Solves x y) (d : D.N.rows V.E)
    (hd : A.N.Strong (W.downPoint d.val.val)) :
    V.tests.eval d.val (W.restrict R.toDescentLaws y) =
      D.rows.onClass d (L.constant R.toDescentLaws x) := by
  let q : W.W.up.regular := ⟨d.val, Y.E.regular_of_strong A.N hd⟩
  let δ : A.N.rows Y.E := ⟨W.W.up.ambient q, hd⟩
  obtain ⟨w, hw, eq⟩ := compat.sourceRow X.d M.d L.measures A.measures.source R.norm
    R.rational R.full R.conjugacy orbitalCharacter _ (L.eval R.toDescentLaws) q d.property hd
    (NormData.consistent (A.reps δ)) (NormData.consistent (D.reps d))
  refine h.eval_restrict (n := D.rows) _ _ δ d 1 w ?_ (fun i hi => hw i hi x) ?_
  · rw [one_mul]
    exact W.eval R.toDescentLaws q y
  · rw [one_smul]
    exact eq

include compat in
/-- A nonzero term at a lower row forces ambient strong regularity. -/
theorem strong_of_active (hx : x ∈ A.boundedClasses) {k : M.tests.Test}
    (hk : L.constant R.toDescentLaws x = M.tests.classOf k)
    (d : D.N.rows V.E) (hd : d ∈ D.activeRows k) : A.N.Strong (W.downPoint d.val.val) := by
  obtain ⟨S, hc, hr, hs⟩ := hx
  by_contra hn
  have ha := W.away_normRegion A hc hr d.val hn
  have hi : IsInducing (Subtype.val : D.N.rows V.E → Regular V.φ) := ⟨rfl⟩
  have ht : Dense {b : D.N.rows V.E | b.val ∈ W.W.commonRows A.N D.N} := by
    apply hi.dense_iff.mpr
    intro b
    refine closure_mono ?_ ((A.interior_common_dense D W) b.val)
    intro p hp
    have h : p ∈ W.W.commonRows A.N D.N := interior_subset hp
    exact ⟨⟨p, h.1⟩, h, rfl⟩
  obtain ⟨b, hb, hb', i, hi, he⟩ := ((mem_closure_iff_frequently.mp (ht d)).and_eventually
    (((continuous_subtype_val.tendsto d).eventually ha).and
      ((D.isOpen_activeRows k).eventually_mem hd))).exists
  obtain ⟨hq, rq, hq'⟩ := hb
  let q : W.W.up.regular := ⟨b.val, rq⟩
  have h := (compat.classes R.norm R.rational q hq hq').image _ hi
  let p : L.L.regular := ⟨i, h.2.1⟩
  apply hb'
  apply hs ⟨W.W.up.ambient q, hq'⟩ (L.L.ambient p) h
  rw [← L.eval R.toDescentLaws p, hk]
  exact he

/-- Vanishing of the restricted stable class at every exceptional point,
independently of the choice of lower matching data. -/
theorem restrict_zero (hx : x ∈ A.boundedClasses) (h : A.rows.Solves x y)
    (d : Regular V.φ) (hd : ¬ A.N.Strong (W.downPoint d.val)) :
    V.tests.eval d (W.restrict R.toDescentLaws y) = 0 := by
  obtain ⟨g, hg⟩ := V.tests.kernel.mkQ_surjective (W.restrict R.toDescentLaws y)
  have hl := R.locallyConstant V.H V.J V.θ V.φ V.E V.S V.coherent V.tori V.s g
  obtain ⟨S, hc, hr, hs⟩ := hx
  obtain ⟨b, hb, he, hu⟩ := ((mem_closure_iff_frequently.mp
    ((A.interior_ambient_dense W) d)).and_eventually
      ((hl.eventually_eq d).and (W.away_normRegion A hc hr d hd))).exists
  have hb' : b ∈ W.W.ambientRows A.N := interior_subset hb
  let q : W.W.up.regular := ⟨b, hb'.1⟩
  let δ : A.N.rows Y.E := ⟨W.W.up.ambient q, hb'.2⟩
  have eq : V.tests.eval d (W.restrict R.toDescentLaws y) =
      V.tests.eval q.val (W.restrict R.toDescentLaws y) := by
    rw [← hg]
    exact he.symm
  refine eq.trans ((W.eval R.toDescentLaws q y).trans ((h δ).trans ?_))
  obtain ⟨f, hf⟩ := X.tests.kernel.mkQ_surjective x
  change X.tests.classOf f = x at hf
  rw [← hf, A.rows.onClass_apply]
  by_contra ne
  obtain ⟨i, hi, hn⟩ := A.active_of_ne ne
  exact hu (hs δ i hi (by rw [← hf]; exact hn))

include compat in
/-- A single ambient solution restricts to all lower rows, including those
whose projections fail ambient strong regularity. -/
theorem solves_restrict_bounded (hx : x ∈ A.boundedClasses) (h : A.rows.Solves x y) :
    D.rows.Solves (L.constant R.toDescentLaws x) (W.restrict R.toDescentLaws y) := by
  intro d
  by_cases hd : A.N.Strong (W.downPoint d.val.val)
  · exact A.restrict_at_strong R D L W compat h d hd
  obtain ⟨k, hk⟩ := M.tests.kernel.mkQ_surjective (L.constant R.toDescentLaws x)
  change M.tests.classOf k = L.constant R.toDescentLaws x at hk
  have hz : D.rows.onClass d (L.constant R.toDescentLaws x) = 0 := by
    rw [← hk, D.rows.onClass_apply]
    by_contra ne
    exact hd (A.strong_of_active R D L W compat hx hk.symm d (D.active_of_ne ne))
  exact (A.restrict_zero R W hx h d.val hd).trans hz.symm

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
