import Langlands.Endoscopy.SimultaneousTransfer.FiberDistributions
import Langlands.Endoscopy.SimultaneousTransfer.SingularIndicators

/-! # Cluster values on small indicators of singular fibers -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis HarmonicAnalysis.Distribution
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
  (A : LocalMatching X Y) (R : RowLaws.{u}) (D : LocalMatching M V)
  (L : SourceLevi X M) (W : TargetLevi Y V)
  (compat : LeviMatching.Compatible L.L W.W A.A D.A) (top : A.rows.ExistsMatches)

/-- The lower row distribution applied after the normalized source constant term. -/
def lowerValue (d : D.N.rows V.E) : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] ℂ :=
  (D.rows.onClass d).comp ((L.constant R.toDescentLaws).comp X.tests.classOf)

/-- The value at `d` is a cluster value along common rows. This requires no choice
of ambient transfer and permits a different approximating row for each test. -/
def Clusters (d : D.N.rows V.E) (f : SchwartzBruhat (rationalPoints X.G)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ b : D.N.rows V.E in 𝓝 d, b.val ∈ W.W.commonRows A.N D.N ∧
    dist (D.lowerValue R L b f) (D.lowerValue R L d f) < ε

/-- At exceptional projections, check the cluster property on representatives
of small indicator functions restricted to the singular fiber. -/
def FiberCluster : Prop :=
  ∀ d : D.N.rows V.E, ¬ A.N.Strong (W.downPoint d.val.val) →
    LocalIndicators (A.singularFiber (W.downPoint d.val.val)) (A.Clusters R D L W d)

theorem frequently_common (d : D.N.rows V.E) :
    ∃ᶠ b : D.N.rows V.E in 𝓝 d, b.val ∈ W.W.commonRows A.N D.N := by
  have hi : IsInducing (Subtype.val : D.N.rows V.E → Regular V.φ) := ⟨rfl⟩
  have ht : Dense {b : D.N.rows V.E | b.val ∈ W.W.commonRows A.N D.N} := by
    apply hi.dense_iff.mpr
    intro b
    refine closure_mono ?_ ((A.interior_common_dense D W) b.val)
    intro p hp
    have h : p ∈ W.W.commonRows A.N D.N := interior_subset hp
    exact ⟨⟨p, h.1⟩, h, rfl⟩
  exact mem_closure_iff_frequently.mp (ht d)

theorem clusters_of_eventually_eq (d : D.N.rows V.E) (f : SchwartzBruhat (rationalPoints X.G))
    (he : ∀ᶠ b : D.N.rows V.E in 𝓝 d, b.val ∈ W.W.commonRows A.N D.N →
      D.lowerValue R L b f = D.lowerValue R L d f) : A.Clusters R D L W d f := by
  intro ε hε
  exact ((A.frequently_common D W d).and_eventually he).mono fun b hb =>
    ⟨hb.1, by rw [hb.2 hb.1, dist_self]; exact hε⟩

theorem fiberCluster_of_variation (var : D.SliceVariation) : A.FiberCluster R D L W := by
  intro d _ p _
  refine ⟨Set.univ, univ_mem, fun U hu hc _ _ =>
    ⟨RankinSelberg.UniformMellin.clopenIndicator U hc hu, fun _ _ => rfl, ?_⟩⟩
  apply A.clusters_of_eventually_eq
  obtain ⟨g, hg⟩ := M.tests.kernel.mkQ_surjective
    (L.constant R.toDescentLaws (X.tests.classOf (RankinSelberg.UniformMellin.clopenIndicator U hc hu)))
  filter_upwards [(D.locallyConstant_rows var g).eventually_eq d] with b hb _
  exact (congrArg (D.rows.onClass b) hg.symm).trans ((D.rows.onClass_apply b g).trans
    (hb.trans ((D.rows.onClass_apply d g).symm.trans (congrArg (D.rows.onClass d) hg))))

include compat in
theorem lower_eventually_restrict {x : X.tests.Q} {y : Y.tests.Q} (h : A.rows.Solves x y)
    (d : D.N.rows V.E) :
    ∀ᶠ b : D.N.rows V.E in 𝓝 d, b.val ∈ W.W.commonRows A.N D.N →
      D.rows.onClass b (L.constant R.toDescentLaws x) =
        V.tests.eval d.val (W.restrict R.toDescentLaws y) := by
  obtain ⟨g, hg⟩ := V.tests.kernel.mkQ_surjective (W.restrict R.toDescentLaws y)
  have hl := R.locallyConstant V.H V.J V.θ V.φ V.E V.S V.coherent V.tori V.s g
  filter_upwards [(continuous_subtype_val.tendsto d).eventually (hl.eventually_eq d.val)] with b hb hc
  rw [← A.restrict_at_strong R D L W compat h b hc.2.2, ← hg]
  exact hb

include compat in
theorem clusters_iff_eval {f : SchwartzBruhat (rationalPoints X.G)} {y : Y.tests.Q}
    (h : A.rows.Solves (X.tests.classOf f) y) (d : D.N.rows V.E) :
    A.Clusters R D L W d f ↔ V.tests.eval d.val (W.restrict R.toDescentLaws y) =
      D.lowerValue R L d f := by
  have he := A.lower_eventually_restrict R D L W compat h d
  constructor
  · intro hc
    by_contra hn
    obtain ⟨b, ⟨hb, lt⟩, eq⟩ := ((hc _ (dist_pos.mpr hn)).and_eventually he).exists
    have e : D.lowerValue R L b f = _ := eq hb
    rw [e] at lt
    exact (lt_irrefl _ lt)
  · intro hv
    exact A.clusters_of_eventually_eq R D L W d f (he.mono fun _ hb h' => (hb h').trans hv)

include compat in
/-- Under ambient existence, the cluster test is necessary and sufficient for
the restriction equations for all source classes. -/
theorem solves_iff_fiberCluster :
    (∀ x : X.tests.Q, D.rows.Solves (L.constant R.toDescentLaws x)
      (W.restrict R.toDescentLaws (A.transfer R.toDescentLaws top x))) ↔
    A.FiberCluster R D L W := by
  let T := A.transfer R.toDescentLaws top
  have ht (x : X.tests.Q) : A.rows.Solves x (T x) :=
    fun j => (A.isTransfer R.toDescentLaws top).eval_apply j x
  constructor
  · intro h d _ p _
    refine ⟨Set.univ, univ_mem, fun U hu hc _ _ =>
      ⟨RankinSelberg.UniformMellin.clopenIndicator U hc hu, fun _ _ => rfl, ?_⟩⟩
    exact (A.clusters_iff_eval R D L W compat (ht _) d).mpr (h _ d)
  · intro h x d
    by_cases hd : A.N.Strong (W.downPoint d.val.val)
    · exact A.restrict_at_strong R D L W compat (ht x) d hd
    let : TotallyDisconnectedSpace (rationalPoints X.G) :=
      Langlands.AlgebraicGeometry.PointTopology.rationalPoint_totallyDisconnectedSpace_of_localField F X.G.X
    let U : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] ℂ :=
      (V.tests.eval d.val).comp ((W.restrict R.toDescentLaws).comp (T.comp X.tests.classOf))
    let B := LinearMap.ker (U - D.lowerValue R L d)
    have mem (f : SchwartzBruhat (rationalPoints X.G)) :
        f ∈ B ↔ U f = D.lowerValue R L d f := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have hz : ∀ f : SchwartzBruhat (rationalPoints X.G),
        (∀ p ∈ A.singularFiber (W.downPoint d.val.val), f p = 0) → f ∈ B := by
      intro f hf
      exact (mem f).mpr (A.restrict_off_boundary R D L W compat (ht _) d
        (A.notMem_activeBoundary_of_vanish f hf))
    have hi : LocalIndicators (A.singularFiber (W.downPoint d.val.val)) (· ∈ B) := by
      intro p hp
      obtain ⟨S, hs, hS⟩ := h d hd p hp
      refine ⟨S, hs, fun v hv hc hpv hvs => ?_⟩
      obtain ⟨f, hf, cf⟩ := hS v hv hc hpv hvs
      exact ⟨f, hf, (mem f).mpr ((A.clusters_iff_eval R D L W compat (ht _) d).mp cf)⟩
    obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
    exact (mem f).mp (hi.all (A.isClosed_singularFiber _) B hz f)

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
