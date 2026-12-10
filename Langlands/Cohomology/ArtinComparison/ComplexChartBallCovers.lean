import Langlands.Cohomology.ArtinComparison.ComplexChartCartanTheoremB
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSectionTopology

/-! # Relatively compact balls in regular complex charts -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Metric Set TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {Y : Over (Spec (.of ℂ))} {d : ℕ}

/-- In the supremum norm, the inverse image of a coordinate ball in a chart is an open
polydisc in the complex point space. -/
def complexChartBall (c : PointChart Y d) (a : Fin d → ℂ) (r : ℝ) :
    Opens (complexPoints Y) :=
  ⟨(complexPointChart c).source ∩ (complexPointChart c) ⁻¹' ball a r,
    (complexPointChart c).isOpen_inter_preimage isOpen_ball⟩

theorem complexChartBall_subset_source (c : PointChart Y d) (a : Fin d → ℂ) (r : ℝ) :
    (complexChartBall c a r : Set (complexPoints Y)) ⊆ (complexPointChart c).source :=
  inter_subset_left

private theorem compact_image_chartClosedBall (c : PointChart Y d) {a : Fin d → ℂ} {r : ℝ}
    (hr : closedBall a r ⊆ (complexPointChart c).target) :
    IsCompact ((complexPointChart c).symm '' closedBall a r) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((complexPointChart c).symm.continuousOn.mono hr)

private theorem closure_complexChartBall_subset_image_closedBall [T2Space (complexPoints Y)]
    (c : PointChart Y d) {a : Fin d → ℂ} {r : ℝ}
    (hr : closedBall a r ⊆ (complexPointChart c).target) :
    closure (complexChartBall c a r : Set (complexPoints Y)) ⊆
      (complexPointChart c).symm '' closedBall a r := by
  apply closure_minimal _ (compact_image_chartClosedBall c hr).isClosed
  intro x hx
  exact ⟨complexPointChart c x, ball_subset_closedBall hx.2, (complexPointChart c).left_inv hx.1⟩

/-- The closure of a chart ball is compact when the closed coordinate ball lies in the target. -/
theorem isCompact_closure_complexChartBall [T2Space (complexPoints Y)]
    (c : PointChart Y d) {a : Fin d → ℂ} {r : ℝ}
    (hr : closedBall a r ⊆ (complexPointChart c).target) :
    IsCompact (closure (complexChartBall c a r : Set (complexPoints Y))) :=
  (compact_image_chartClosedBall c hr).of_isClosed_subset isClosed_closure
    (closure_complexChartBall_subset_image_closedBall c hr)

/-- A closed coordinate ball strictly inside a larger coordinate ball gives containment of
the closure of the corresponding smaller open in the larger open. -/
theorem closure_complexChartBall_subset [T2Space (complexPoints Y)]
    (c : PointChart Y d) {a : Fin d → ℂ} {r s : ℝ} (hrs : r < s)
    (hs : closedBall a s ⊆ (complexPointChart c).target) :
    closure (complexChartBall c a r : Set (complexPoints Y)) ⊆ complexChartBall c a s := by
  let e := complexPointChart c
  have hr : closedBall a r ⊆ e.target := (closedBall_subset_closedBall hrs.le).trans hs
  intro x hx
  obtain ⟨v, hv, rfl⟩ := closure_complexChartBall_subset_image_closedBall c hr hx
  exact ⟨e.map_target (hr hv), by
    change e (e.symm v) ∈ ball a s
    rw [e.right_inv (hr hv)]
    exact closedBall_subset_ball hrs hv⟩

/-- Every open neighbourhood of a smooth complex point contains a pair of nested
regular chart balls, with the larger closed coordinate ball inside the chart target. -/
theorem exists_complexChartBall_pair [Smooth Y.hom] {U : Opens (complexPoints Y)}
    {x : complexPoints Y} (hx : x ∈ U) :
    ∃ (d : ℕ) (c : PointChart Y d) (a : Fin d → ℂ) (r s : ℝ),
      0 < r ∧ r < s ∧ closedBall a s ⊆ (complexPointChart c).target ∧
      x ∈ complexChartBall c a r ∧ complexChartBall c a s ≤ U := by
  obtain ⟨d, c, hc⟩ := exists_pointChart ((rationalPointEquiv ℂ Y).symm x)
  let e := complexPointChart c
  have he : x ∈ e.source := (mem_complexPointChart_source c x).mpr hc
  let a := e x
  have ha : a ∈ e.target ∩ e.symm ⁻¹' (U : Set _) :=
    ⟨e.map_source he, by
      change e.symm (e x) ∈ (U : Set (complexPoints Y))
      rw [e.left_inv he]
      exact hx⟩
  obtain ⟨R, hR, hRU⟩ :=
    Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm U.isOpen) a ha
  have hclosed : closedBall a (R / 2) ⊆ e.target ∩ e.symm ⁻¹' (U : Set _) :=
    (closedBall_subset_ball (by linarith)).trans hRU
  refine ⟨d, c, a, R / 4, R / 2, by positivity, by linarith,
    hclosed.trans inter_subset_left, ⟨he, mem_ball_self (by positivity)⟩, ?_⟩
  intro y hy
  have hy' := (hclosed (ball_subset_closedBall hy.2)).2
  change e.symm (e y) ∈ U at hy'
  rwa [e.left_inv hy.1] at hy'

private def complexChartCoordDifference (c : PointChart Y d)
    {U : Opens (complexPoints Y)} (hU : (U : Set _) ⊆ (complexPointChart c).source)
    (k : Fin d) (a : ℂ) : complexHolomorphicSections Y U :=
  ⟨fun x => complexPointChart c x k - a, fun x => by
    let e := complexPointChart c
    refine ⟨fun y => e y k - a, (isComplexAnalyticAt_iff_of_complexPointChart c (hU x.2)).mpr ?_,
      Eventually.of_forall fun _ _ => rfl⟩
    have h : AnalyticAt ℂ (fun z : Fin d → ℂ => z k - a) (e x) :=
      ((ContinuousLinearMap.proj (R := ℂ) k).analyticAt (e x)).sub analyticAt_const
    exact h.congr ((e.eventually_right_inverse' (hU x.2)).mono
      fun z hz => congrArg (fun w : Fin d → ℂ => w k - a) hz.symm)⟩

private theorem isClosed_complexHolomorphicHull (U : Opens (complexPoints Y)) (K : Set U) :
    IsClosed (complexHolomorphicHull U K) := by
  let F (f : complexHolomorphicSections Y U) (b : ℝ) : Set U := {x | ‖f.1 x‖ ≤ b}
  have he : complexHolomorphicHull U K =
      ⋂ (f : complexHolomorphicSections Y U) (b : ℝ) (_ : ∀ y ∈ K, ‖f.1 y‖ ≤ b), F f b := by
    ext x
    simp [F, complexHolomorphicHull]
  rw [he]
  exact isClosed_iInter fun f => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_le (continuous_complexHolomorphicSection f).norm continuous_const

/-- A nonempty finite intersection of relatively compact regular chart balls is
holomorphically convex. Each coordinate of each chart restricts to a holomorphic
function on the intersection. -/
theorem isComplexHolomorphicallyConvex_iInf_complexChartBall [T2Space (complexPoints Y)]
    {ι : Type*} [Finite ι] [Nonempty ι] (dim : ι → ℕ) (c : (i : ι) → PointChart Y (dim i))
    (a : (i : ι) → Fin (dim i) → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (htarget : ∀ i, closedBall (a i) (r i) ⊆ (complexPointChart (c i)).target) :
    IsComplexHolomorphicallyConvex (⨅ i, complexChartBall (c i) (a i) (r i)) := by
  classical
  let V := ⨅ i, complexChartBall (c i) (a i) (r i)
  let e (i : ι) := complexPointChart (c i)
  have hV (i : ι) : V ≤ complexChartBall (c i) (a i) (r i) := iInf_le _ i
  have hsource (i : ι) : (V : Set (complexPoints Y)) ⊆ (e i).source :=
    fun _ hx => (hV i hx).1
  intro K hK
  let H := complexHolomorphicHull V K
  let A := Subtype.val '' H
  have hmargin (i : ι) :
      ∃ b : ℝ, 0 ≤ b ∧ b < r i ∧ ∀ x ∈ K, ‖e i x - a i‖ ≤ b := by
    by_cases hne : K.Nonempty
    · have hcont : Continuous fun x : V => ‖e i x - a i‖ :=
        (((continuousOn_iff_continuous_domRestrict.mp
          ((e i).continuousOn.mono (hsource i))).sub continuous_const)).norm
      obtain ⟨x, _, hx⟩ := hK.exists_isMaxOn hne hcont.continuousOn
      have hball : e i x ∈ ball (a i) (r i) := (hV i x.2).2
      exact ⟨‖e i x - a i‖, norm_nonneg _, (by
        simpa only [mem_ball, dist_eq_norm] using hball),
        fun y hy => hx hy⟩
    · exact ⟨0, le_rfl, hr i, fun x hx => (hne ⟨x, hx⟩).elim⟩
  choose b hb₀ hb hbound using hmargin
  let C (i : ι) := (e i).symm '' closedBall (a i) (b i)
  have hsubset (i : ι) : closedBall (a i) (b i) ⊆ (e i).target :=
    (closedBall_subset_closedBall (hb i).le).trans (htarget i)
  have hCcompact (i : ι) : IsCompact (C i) := compact_image_chartClosedBall _ (hsubset i)
  have hAC (i : ι) : closure A ⊆ C i := by
    apply closure_minimal _ (hCcompact i).isClosed
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨e i x, ?_, (e i).left_inv (hsource i x.2)⟩
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (hb₀ i)]
    intro k
    exact hx (complexChartCoordDifference (c i) (hsource i) k (a i k)) (b i)
      fun y hy => (norm_le_pi_norm (e i y - a i) k).trans (hbound i y hy)
  have hAV : closure A ⊆ (V : Set (complexPoints Y)) := by
    intro x hx
    rw [show (V : Set (complexPoints Y)) =
      ⋂ i, (complexChartBall (c i) (a i) (r i) : Set (complexPoints Y))
      from Opens.coe_iInf _, mem_iInter]
    intro i
    obtain ⟨w, hw, rfl⟩ := hAC i hx
    exact ⟨(e i).map_target (hsubset i hw), by
      change e i ((e i).symm w) ∈ ball (a i) (r i)
      rw [(e i).right_inv (hsubset i hw)]
      exact closedBall_subset_ball (hb i) hw⟩
  have hClosed : IsClosed H := isClosed_complexHolomorphicHull V K
  have hA : closure A = A := by
    apply le_antisymm _ subset_closure
    intro x hx
    refine ⟨⟨x, hAV hx⟩, ?_, rfl⟩
    rw [← hClosed.closure_eq, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact hx
  let i : ι := Classical.choice inferInstance
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  change IsCompact A
  rw [← hA]
  exact (hCcompact i).of_isClosed_subset isClosed_closure (hAC i)

/-- Two covers using the same charts and centers, with strictly nested radii. -/
structure NestedComplexChartBallCover (Y : Over (Spec (.of ℂ))) (k : ℕ) where
  dim : Fin k → ℕ
  chart : (i : Fin k) → PointChart Y (dim i)
  center : (i : Fin k) → Fin (dim i) → ℂ
  innerRadius : Fin k → ℝ
  outerRadius : Fin k → ℝ
  inner_pos (i : Fin k) : 0 < innerRadius i
  inner_lt_outer (i : Fin k) : innerRadius i < outerRadius i
  outer_closed_subset (i : Fin k) :
    closedBall (center i) (outerRadius i) ⊆ (complexPointChart (chart i)).target
  covers (x : complexPoints Y) : ∃ i : Fin k, x ∈ complexChartBall (chart i)
    (center i) (innerRadius i)

namespace NestedComplexChartBallCover

variable {k : ℕ} (C : NestedComplexChartBallCover Y k)

/-- The smaller opens of the nested cover. -/
def inner (i : Fin k) : Opens (complexPoints Y) :=
  complexChartBall (C.chart i) (C.center i) (C.innerRadius i)

/-- The larger opens of the nested cover. -/
def outer (i : Fin k) : Opens (complexPoints Y) :=
  complexChartBall (C.chart i) (C.center i) (C.outerRadius i)

theorem inner_closed_subset (i : Fin k) :
    closedBall (C.center i) (C.innerRadius i) ⊆ (complexPointChart (C.chart i)).target :=
  (closedBall_subset_closedBall (C.inner_lt_outer i).le).trans (C.outer_closed_subset i)

theorem isComplexHolomorphicallyConvex_innerInter [T2Space (complexPoints Y)]
    {ι : Type*} [Finite ι] [Nonempty ι] (σ : ι → Fin k) :
    IsComplexHolomorphicallyConvex (⨅ j, C.inner (σ j)) :=
  isComplexHolomorphicallyConvex_iInf_complexChartBall
    (fun j => C.dim (σ j)) (fun j => C.chart (σ j)) (fun j => C.center (σ j))
    (C.innerRadius ∘ σ) (fun j => C.inner_pos (σ j)) (fun j => C.inner_closed_subset (σ j))

theorem isComplexHolomorphicallyConvex_outerInter [T2Space (complexPoints Y)]
    {ι : Type*} [Finite ι] [Nonempty ι] (σ : ι → Fin k) :
    IsComplexHolomorphicallyConvex (⨅ j, C.outer (σ j)) :=
  isComplexHolomorphicallyConvex_iInf_complexChartBall
    (fun j => C.dim (σ j)) (fun j => C.chart (σ j)) (fun j => C.center (σ j))
    (C.outerRadius ∘ σ) (fun j => (C.inner_pos (σ j)).trans (C.inner_lt_outer (σ j)))
    (fun j => C.outer_closed_subset (σ j))

/-- The inner intersection has compact closure in the corresponding outer intersection. -/
theorem closure_innerInter [T2Space (complexPoints Y)]
    {ι : Type*} [Finite ι] [Nonempty ι] (σ : ι → Fin k) :
    let V : Opens (complexPoints Y) := ⨅ j, C.inner (σ j)
    let U : Opens (complexPoints Y) := ⨅ j, C.outer (σ j)
    IsCompact (closure (V : Set (complexPoints Y))) ∧
      closure (V : Set (complexPoints Y)) ⊆ (U : Set (complexPoints Y)) := by
  classical
  let j₀ : ι := Classical.choice inferInstance
  have hsub (j : ι) :
      ((⨅ j, C.inner (σ j) : Opens (complexPoints Y)) : Set (complexPoints Y)) ⊆
        (C.inner (σ j) : Set (complexPoints Y)) := by
    change (⨅ j, C.inner (σ j)) ≤ C.inner (σ j)
    exact iInf_le _ j
  constructor
  · have hcompact := isCompact_closure_complexChartBall _ (C.inner_closed_subset (σ j₀))
    exact hcompact.of_isClosed_subset isClosed_closure (closure_mono (hsub j₀))
  · intro x hx
    rw [Opens.coe_iInf, mem_iInter]
    intro j
    exact closure_complexChartBall_subset _ (C.inner_lt_outer (σ j))
      (C.outer_closed_subset (σ j)) (closure_mono (hsub j) hx)

end NestedComplexChartBallCover

/-- A compact smooth complex point space admits a finite nested chart-ball cover
subordinate to a prescribed neighbourhood of each point. -/
theorem exists_nestedComplexChartBallCover [Smooth Y.hom] [CompactSpace (complexPoints Y)]
    (W : complexPoints Y → Opens (complexPoints Y)) (hW : ∀ x, x ∈ W x) :
    ∃ (k : ℕ) (C : NestedComplexChartBallCover Y k) (p : Fin k → complexPoints Y),
      ∀ i, C.outer i ≤ W (p i) := by
  classical
  choose d c a r s hr hrs hst hx hsW using fun x => exists_complexChartBall_pair (hW x)
  let V (x : complexPoints Y) := complexChartBall (c x) (a x) (r x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set (complexPoints Y)))
    (fun x => (V x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  let e := Fintype.equivFin (↑t : Type)
  let p (i : Fin (Fintype.card (↑t : Type))) := (e.symm i).1
  refine ⟨_, ⟨d ∘ p, fun i => c (p i), fun i => a (p i), r ∘ p, s ∘ p,
    fun i => hr (p i), fun i => hrs (p i), fun i => hst (p i), ?_⟩, p, fun i => hsW (p i)⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  refine ⟨e ⟨y, hy⟩, ?_⟩
  change x ∈ V (e.symm (e ⟨y, hy⟩)).1
  rw [e.symm_apply_apply]
  exact hxy

end Langlands.Cohomology.ArtinComparison
