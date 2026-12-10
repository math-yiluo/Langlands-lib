import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicChartGerms
import Langlands.Cohomology.ArtinComparison.ComplexChartCartanTheoremB
import Mathlib.Order.Closure
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Compact hulls in regular complex charts

Compactness of the hull gives an exhaustion by compact sets equal to their hulls. On each
such compact, finitely many strict bounds on holomorphic functions suffice to isolate a
compact neighborhood inside a prescribed open.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointManifold

namespace Langlands.Cohomology.ArtinComparison

variable {X ι : Type*}

/-- The hull defined by the norm bounds of a family of complex-valued functions. -/
def functionNormHull (f : ι → X → ℂ) : ClosureOperator (Set X) :=
  ClosureOperator.mk₂
    (fun K => {x | ∀ i b, (∀ y ∈ K, ‖f i y‖ ≤ b) → ‖f i x‖ ≤ b})
    (fun _ _ hx _ _ hb => hb _ hx)
    (fun _ _ h _ hx i b hb => hx i b (fun _y hy => h hy i b hb))

private theorem exists_compactExhaustion_fixed [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] (hull : ClosureOperator (Set X))
    (hcompact : ∀ K, IsCompact K → IsCompact (hull K)) :
    ∃ K : CompactExhaustion X, ∀ n, hull (K n) = K n := by
  let base := CompactExhaustion.choice X
  have step (n : ℕ) : ∃ m, n < m ∧ hull (base n) ⊆ interior (base m) := by
    obtain ⟨m, hm⟩ := base.exists_superset_of_isCompact (hcompact _ (base.isCompact n))
    exact ⟨max n m + 1, Nat.lt_succ_of_le (le_max_left _ _),
      hm.trans (base.subset_interior (Nat.lt_succ_of_le (le_max_right _ _)))⟩
  choose next hnext_gt hnext using step
  let index : ℕ → ℕ := Nat.rec 0 (fun _ n => next n)
  have hindex (n : ℕ) : n ≤ index n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hnext_gt (index n)))
  let K : CompactExhaustion X :=
    { toFun := fun n => hull (base (index n))
      isCompact' := fun n => hcompact _ (base.isCompact (index n))
      subset_interior_succ' := fun n => (hnext (index n)).trans (interior_mono (hull.le_closure _))
      iUnion_eq' := iUnion_eq_univ_iff.2 fun x => by
        obtain ⟨n, hn⟩ := base.exists_mem x
        exact ⟨n, hull.le_closure _ (base.subset (hindex n) hn)⟩ }
  exact ⟨K, fun n => hull.idempotent (base (index n))⟩

private theorem exists_finite_norm_separators [TopologicalSpace X] (f : ι → X → ℂ)
    (hf : ∀ i, Continuous (f i)) {K L : Set X} (hL : IsCompact L)
    (hsep : Disjoint L (functionNormHull f K)) :
    ∃ s : Finset (ι × ℝ),
      (∀ a ∈ s, ∀ x ∈ K, ‖f a.1 x‖ < a.2) ∧
      ∀ x ∈ L, ∃ a ∈ s, a.2 < ‖f a.1 x‖ := by
  classical
  let Bounds := {a : ι × ℝ // ∀ x ∈ K, ‖f a.1 x‖ < a.2}
  let W (a : Bounds) : Set X := {x | a.1.2 < ‖f a.1.1 x‖}
  have hcover : L ⊆ ⋃ a, W a := by
    intro x hx
    have h := Set.disjoint_left.mp hsep hx
    change ¬ (∀ i b, (∀ y ∈ K, ‖f i y‖ ≤ b) → ‖f i x‖ ≤ b) at h
    push Not at h
    obtain ⟨i, b, hb, hbx⟩ := h
    obtain ⟨r, hr, hrx⟩ := exists_between hbx
    exact mem_iUnion.2 ⟨⟨(i, r), fun y hy => (hb y hy).trans_lt hr⟩, hrx⟩
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover W
    (fun a => isOpen_lt continuous_const (hf a.1.1).norm) hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact b.2
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
    exact ⟨a.1, Finset.mem_image_of_mem _ ha, hxa⟩

variable {Y : Over (Spec (.of ℂ))}

/-- Every scalar holomorphic section is continuous on its domain. -/
theorem continuous_complexHolomorphicSection {U : Opens (complexPoints Y)}
    (f : complexHolomorphicSections Y U) : Continuous f.1 := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g, hg, he⟩ := f.2 x
  have hv : ContinuousAt (fun y : U => (y : complexPoints Y)) x :=
    continuous_subtype_val.continuousAt
  refine (hg.continuousAt.comp hv).congr ?_
  filter_upwards [hv he] with y hy
  exact (hy y.2).symm

variable {d : ℕ} (c : PointChart Y d) {U : Opens (complexPoints Y)}
    (hU : (U : Set (complexPoints Y)) ⊆ (complexPointChart c).source)

include c hU

private theorem chart_locallyCompactSpace : LocallyCompactSpace U := by
  have hopen := (complexPointChart c).isOpen_image_of_subset_source U.isOpen hU
  let := hopen.locallyCompactSpace
  exact ((complexPointChart c).homeomorphOfImageSubsetSource hU rfl).locallyCompactSpace_iff.mpr
    inferInstance

private theorem chart_secondCountableTopology : SecondCountableTopology U :=
  ((complexPointChart c).homeomorphOfImageSubsetSource hU rfl).secondCountableTopology

/-- A holomorphic section expressed in chart coordinates, with zero used outside its domain. -/
noncomputable def chartSection (f : complexHolomorphicSections Y U) (z : Fin d → ℂ) : ℂ :=
  open Classical in
  if hz : (complexPointChart c).symm z ∈ U then f.1 ⟨_, hz⟩ else 0

/-- In the image of its domain, a holomorphic section is analytic in the chart coordinates. -/
theorem analyticOnNhd_chartSection (f : complexHolomorphicSections Y U) :
    AnalyticOnNhd ℂ (chartSection c f) ((complexPointChart c) '' (U : Set (complexPoints Y))) := by
  rintro _ ⟨x, hx, rfl⟩
  let e := complexPointChart c
  have hxsource : x ∈ e.source := hU hx
  obtain ⟨g, hg, he⟩ := f.2 ⟨x, hx⟩
  have hg' := (isComplexAnalyticAt_iff_of_complexPointChart c hxsource).mp hg
  apply hg'.congr
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt, e.left_inv hxsource] using
      e.continuousAt_symm (e.map_source hxsource)
  filter_upwards [ht.eventually he, ht.eventually (U.isOpen.mem_nhds hx)] with z hz hUz
  change g (e.symm z) = chartSection c f z
  unfold chartSection
  rw [dite_eq_left (show (complexPointChart c).symm z ∈ U from hUz)]
  exact (hz hUz).symm

/-- In a regular chart, compactness of the holomorphic hulls gives an exhaustion whose
members are equal to their own holomorphic hulls. -/
theorem exists_compactExhaustion_fixed_complexHolomorphicHull
    (hcompact : IsComplexHolomorphicallyConvex U) :
    ∃ K : CompactExhaustion U, ∀ n, complexHolomorphicHull U (K n) = K n := by
  let := chart_locallyCompactSpace c hU
  let := chart_secondCountableTopology c hU
  exact exists_compactExhaustion_fixed (functionNormHull (fun f : complexHolomorphicSections Y U => f.1))
    hcompact

omit c hU in
/-- Finitely many strict norm bounds hold on a compact equal to its hull and exclude
the boundary of a compact neighborhood within any prescribed open. -/
theorem exists_finite_norm_bounds [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (f : ι → X → ℂ) (hf : ∀ i, Continuous (f i)) {K V : Set X} (hK : IsCompact K)
    (hfixed : functionNormHull f K = K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (C : Set X) (s : Finset (ι × ℝ)),
      K ⊆ interior C ∩ {x | ∀ a ∈ s, ‖f a.1 x‖ < a.2} ∧
      C ∩ {x | ∀ a ∈ s, ‖f a.1 x‖ ≤ a.2} ⊆ interior C ∧
      C ⊆ V ∧ IsCompact C ∧ ∀ a ∈ s, 0 < a.2 := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · refine ⟨∅, ∅, ?_⟩
    simp
  obtain ⟨C, hC, hKC, hCV⟩ := exists_compact_between hK hV hKV
  have hboundary : IsCompact (C \ interior C) := hC.diff isOpen_interior
  have hdisjoint : Disjoint (C \ interior C) (functionNormHull f K) := by
    rw [hfixed]
    exact Set.disjoint_left.2 fun _ hx hxK => hx.2 (hKC hxK)
  obtain ⟨s, hsmall, hlarge⟩ := exists_finite_norm_separators f hf hboundary hdisjoint
  refine ⟨C, s, fun x hx => ⟨hKC hx, fun a ha => hsmall a ha x hx⟩, ?_, hCV, hC,
    fun a ha => (norm_nonneg _).trans_lt (hsmall a ha y hy)⟩
  intro x hx
  by_contra hn
  obtain ⟨a, ha, hax⟩ := hlarge x ⟨hx.1, hn⟩
  exact (hax.not_ge (hx.2 a ha)).elim

end Langlands.Cohomology.ArtinComparison
