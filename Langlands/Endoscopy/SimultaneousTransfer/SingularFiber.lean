import Langlands.Endoscopy.SimultaneousTransfer.SingularSources

/-! # Pointwise support of Levi matching at exceptional rows -/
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

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {Y V : StableSpace F}
  (A : LocalMatching X Y)

/-- Sources of singular limiting pairs over one fixed rational target. -/
def singularFiber (z : rationalPoints Y.H) : Set (rationalPoints X.G) :=
  (fun p => (p, z)) ⁻¹' A.singularPairs

theorem singularFiber_subset (z : rationalPoints Y.H) : A.singularFiber z ⊆ A.singularSources :=
  fun p hp => ⟨(p, z), hp, rfl⟩

variable [CharZero F]

theorem isClosed_singularFiber (z : rationalPoints Y.H) : IsClosed (A.singularFiber z) :=
  A.isClosed_singularPairs.preimage (continuous_id.prodMk continuous_const)

theorem notMem_activeBoundary_of_vanish {z : rationalPoints Y.H}
    (f : SchwartzBruhat (rationalPoints X.G)) (hf : ∀ p ∈ A.singularFiber z, f p = 0) :
    z ∉ A.activeBoundary (X.tests.classOf f) := by
  intro hz
  obtain ⟨p, hp, hr⟩ := A.activeBoundary_pair f hz
  exact hp (hf p hr)

variable (R : RowLaws.{u}) (D : LocalMatching M V) (L : SourceLevi X M) (W : TargetLevi Y V)
  (compat : LeviMatching.Compatible L.L W.W A.A D.A) {x : X.tests.Q} {y : Y.tests.Q}

/-- Support of a restricted ambient solution, even without lower matching data. -/
theorem closure_of_restrict (h : A.rows.Solves x y) (d : Regular V.φ)
    (ne : V.tests.eval d (W.restrict R.toDescentLaws y) ≠ 0) :
    W.downPoint d.val ∈ closure (A.activeLocus x) := by
  obtain ⟨g, hg⟩ := V.tests.kernel.mkQ_surjective (W.restrict R.toDescentLaws y)
  have hl := R.locallyConstant V.H V.J V.θ V.φ V.E V.S V.coherent V.tori V.s g
  apply mem_closure_iff_frequently.mpr
  intro hn
  have ht := (W.continuous_downPoint.comp continuous_subtype_val).tendsto d
  obtain ⟨b, hb, he, hu⟩ := ((mem_closure_iff_frequently.mp
    ((A.interior_ambient_dense W) d)).and_eventually
      ((hl.eventually_eq d).and (ht.eventually hn))).exists
  have hb' : b ∈ W.W.ambientRows A.N := interior_subset hb
  let q : W.W.up.regular := ⟨b, hb'.1⟩
  let δ : A.N.rows Y.E := ⟨W.W.up.ambient q, hb'.2⟩
  have eq : V.tests.eval d (W.restrict R.toDescentLaws y) =
      V.tests.eval q.val (W.restrict R.toDescentLaws y) := by
    rw [← hg]
    exact he.symm
  have hne : A.rows.onClass δ x ≠ 0 := by
    rw [← h δ, ← W.eval R.toDescentLaws q, ← eq]
    exact ne
  obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
  rw [show X.tests.kernel.mkQ f = X.tests.classOf f from rfl, A.rows.onClass_apply] at hne
  obtain ⟨i, hi, hi'⟩ := A.active_of_ne hne
  exact hu ⟨i, hi.2.2, hi'⟩

include compat in
/-- A single active lower source term forces the projection to lie in the
closure of the ambient active locus, independently of cancellation. -/
theorem closure_of_lower {k : M.tests.Test} (hk : L.constant R.toDescentLaws x = M.tests.classOf k)
    (d : D.N.rows V.E) (hd : d ∈ D.activeRows k) :
    W.downPoint d.val.val ∈ closure (A.activeLocus x) := by
  have hi : IsInducing (Subtype.val : D.N.rows V.E → Regular V.φ) := ⟨rfl⟩
  have ht : Dense {b : D.N.rows V.E | b.val ∈ W.W.commonRows A.N D.N} := by
    apply hi.dense_iff.mpr
    intro b
    refine closure_mono ?_ ((A.interior_common_dense D W) b.val)
    intro p hp
    have h : p ∈ W.W.commonRows A.N D.N := interior_subset hp
    exact ⟨⟨p, h.1⟩, h, rfl⟩
  apply mem_closure_iff_frequently.mpr
  intro hn
  have hl := ((W.continuous_downPoint.comp continuous_subtype_val).comp continuous_subtype_val).tendsto d
  obtain ⟨b, hb, hb', i, hi, he⟩ := ((mem_closure_iff_frequently.mp (ht d)).and_eventually
    ((hl.eventually hn).and ((D.isOpen_activeRows k).eventually_mem hd))).exists
  obtain ⟨hq, rq, hq'⟩ := hb
  let q : W.W.up.regular := ⟨b.val, rq⟩
  have h := (compat.classes R.norm R.rational q hq hq').image _ hi
  let p : L.L.regular := ⟨i, h.2.1⟩
  apply hb'
  refine ⟨L.L.ambient p, h.2.2, ?_⟩
  rw [← L.eval R.toDescentLaws p, hk]
  exact he

theorem restrict_zero_at (h : A.rows.Solves x y) (d : Regular V.φ)
    (hd : ¬ A.N.Strong (W.downPoint d.val)) (hx : W.downPoint d.val ∉ A.activeBoundary x) :
    V.tests.eval d (W.restrict R.toDescentLaws y) = 0 := by
  by_contra ne
  exact hx ⟨A.closure_of_restrict R W h d ne, hd⟩

include compat in
theorem lower_zero_at (d : D.N.rows V.E) (hd : ¬ A.N.Strong (W.downPoint d.val.val))
    (hx : W.downPoint d.val.val ∉ A.activeBoundary x) :
    D.rows.onClass d (L.constant R.toDescentLaws x) = 0 := by
  obtain ⟨k, hk⟩ := M.tests.kernel.mkQ_surjective (L.constant R.toDescentLaws x)
  change M.tests.classOf k = L.constant R.toDescentLaws x at hk
  rw [← hk, D.rows.onClass_apply]
  by_contra ne
  exact hx ⟨A.closure_of_lower R D L W compat hk.symm d (D.active_of_ne ne), hd⟩

include compat in
/-- Off the active boundary, the individual restriction equation follows
from the ambient equations alone. -/
theorem restrict_off_boundary (h : A.rows.Solves x y) (d : D.N.rows V.E)
    (hx : W.downPoint d.val.val ∉ A.activeBoundary x) :
    V.tests.eval d.val (W.restrict R.toDescentLaws y) =
      D.rows.onClass d (L.constant R.toDescentLaws x) := by
  by_cases hd : A.N.Strong (W.downPoint d.val.val)
  · exact A.restrict_at_strong R D L W compat h d hd
  exact (A.restrict_zero_at R W h d.val hd hx).trans (A.lower_zero_at R D L W compat d hd hx).symm

include compat in
/-- Away from the strong locus the two values separately depend only on
the source test restricted to the singular fiber of that one projection. -/
theorem restrict_fiber_eq {f f' : SchwartzBruhat (rationalPoints X.G)} {y' : Y.tests.Q}
    (h : A.rows.Solves (X.tests.classOf f) y) (h' : A.rows.Solves (X.tests.classOf f') y')
    (d : D.N.rows V.E) (hd : ¬ A.N.Strong (W.downPoint d.val.val))
    (he : Set.EqOn f f' (A.singularFiber (W.downPoint d.val.val))) :
    V.tests.eval d.val (W.restrict R.toDescentLaws y) =
      V.tests.eval d.val (W.restrict R.toDescentLaws y') ∧
    D.rows.onClass d (L.constant R.toDescentLaws (X.tests.classOf f)) =
      D.rows.onClass d (L.constant R.toDescentLaws (X.tests.classOf f')) := by
  have hs : A.rows.Solves (X.tests.classOf (f - f')) (y - y') := by
    intro j
    rw [map_sub, h j, h' j, map_sub, map_sub]
  have hn := A.notMem_activeBoundary_of_vanish (z := W.downPoint d.val.val) (f - f')
    (fun _ hp => sub_eq_zero.mpr (he hp))
  have hv := A.restrict_zero_at R W hs d.val hd hn
  have hu := A.lower_zero_at R D L W compat d hd hn
  simpa only [map_sub, sub_eq_zero] using And.intro hv hu

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
