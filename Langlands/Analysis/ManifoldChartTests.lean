import Langlands.Analysis.ManifoldTestDistribution
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth tests supported inside a manifold chart -/

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false

namespace Langlands.Analysis.ManifoldTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (x : M) (L : Compacts E) (hL : (L : Set E) ⊆ (extChartAt I x).target)

omit [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
include hL in
private theorem mem_chart_compact_iff (p : M) :
    p ∈ (extChartAt I x).symm '' (L : Set E) ↔
      p ∈ (extChartAt I x).source ∧ extChartAt I x p ∈ L := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(extChartAt I x).map_target (hL hy), ?_⟩
    rwa [(extChartAt I x).right_inv (hL hy)]
  · rintro ⟨hp, hcoord⟩
    exact ⟨extChartAt I x p, hcoord, (extChartAt I x).left_inv hp⟩

omit [T2Space M] [I.Boundaryless] in
include hL in
/-- The image of a compact set under an inverse chart is compact in
the manifold. -/
theorem isCompact_chartTestSupport : IsCompact ((extChartAt I x).symm '' (L : Set E)) :=
  L.isCompact.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).continuousOn.mono hL)

private def extendChartFun (g : 𝓓_{L}(E, ℂ)) : M → ℂ :=
  (extChartAt I x).source.indicator ((g : E → ℂ) ∘ extChartAt I x)

omit [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
include hL in
private theorem support_extendChartFun (g : 𝓓_{L}(E, ℂ)) :
    support (extendChartFun I x L g) ⊆ (extChartAt I x).symm '' (L : Set E) := by
  intro p hp
  have hsource : p ∈ (extChartAt I x).source := by
    by_contra hn
    exact hp (indicator_of_notMem hn _)
  have hcoord : extChartAt I x p ∈ L := by
    by_contra hn
    exact hp ((indicator_of_mem hsource _).trans (g.zero_on_compl hn))
  exact (mem_chart_compact_iff I x L hL p).2 ⟨hsource, hcoord⟩

omit [I.Boundaryless] in
include hL in
private theorem contMDiff_extendChartFun (g : 𝓓_{L}(E, ℂ)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (extendChartFun I x L g) := by
  intro p
  by_cases hp : p ∈ (extChartAt I x).source
  · have hsmooth : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ ((g : E → ℂ) ∘ extChartAt I x)
        (extChartAt I x).source := by
      apply g.contDiff.contMDiff.comp_contMDiffOn
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact ((hsmooth p hp).contMDiffAt ((isOpen_extChartAt_source x).mem_nhds hp))
      |>.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extChartAt_source x).mem_nhds hp] with q hq
        exact indicator_of_mem hq _)
  · have hnot : p ∉ (extChartAt I x).symm '' (L : Set E) :=
      fun h => hp ((mem_chart_compact_iff I x L hL p).1 h).1
    have hclosed := (isCompact_chartTestSupport I x L hL).isClosed
    refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with q hq
    exact notMem_support.mp (fun h => hq (support_extendChartFun I x L hL g h))

/-- Pull back a Euclidean test through a manifold chart and extend it by
zero, linearly in the test. -/
def ofChartTest : 𝓓_{L}(E, ℂ) →ₗ[ℂ] ManifoldTestFunction I M where
  toFun g :=
    ⟨extendChartFun I x L g, contMDiff_extendChartFun I x L hL g,
      (isCompact_chartTestSupport I x L hL).of_isClosed_subset isClosed_closure
        (closure_minimal (support_extendChartFun I x L hL g)
          (isCompact_chartTestSupport I x L hL).isClosed)⟩
  map_add' g h := by
    apply Subtype.ext
    funext p
    change extendChartFun I x L (g + h) p =
      extendChartFun I x L g p + extendChartFun I x L h p
    unfold extendChartFun
    by_cases hp : p ∈ (extChartAt I x).source
    · simp only [indicator_of_mem hp, comp_apply, FunLike.coe_add, Pi.add_apply]
    · simp only [indicator_of_notMem hp, add_zero]
  map_smul' c g := by
    apply Subtype.ext
    funext p
    change extendChartFun I x L (c • g) p = c • extendChartFun I x L g p
    unfold extendChartFun
    by_cases hp : p ∈ (extChartAt I x).source
    · simp only [indicator_of_mem hp, comp_apply, FunLike.coe_smul, Pi.smul_apply]
    · simp only [indicator_of_notMem hp, smul_zero]

omit [I.Boundaryless] in
theorem ofChartTest_apply (g : 𝓓_{L}(E, ℂ)) (p : M) :
    (ofChartTest I x L hL g : M → ℂ) p =
      (extChartAt I x).source.indicator ((g : E → ℂ) ∘ extChartAt I x) p := rfl

omit [I.Boundaryless] in
theorem tsupport_ofChartTest_subset (g : 𝓓_{L}(E, ℂ)) :
    tsupport (ofChartTest I x L hL g : M → ℂ) ⊆ (extChartAt I x).symm '' (L : Set E) :=
  closure_minimal (support_extendChartFun I x L hL g) (isCompact_chartTestSupport I x L hL).isClosed

private def restrictChartFun (f : ManifoldTestFunction I M) : E → ℂ :=
  (extChartAt I x).target.indicator ((f : M → ℂ) ∘ (extChartAt I x).symm)

omit [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
include hL in
private theorem support_restrictChartFun (f : ManifoldTestFunction I M)
    (hf : tsupport (f : M → ℂ) ⊆ (extChartAt I x).symm '' (L : Set E)) :
    support (restrictChartFun I x f) ⊆ L := by
  intro y hy
  by_cases he : y ∈ (extChartAt I x).target
  · have hm : (extChartAt I x).symm y ∈ support (f : M → ℂ) := by
      intro hz
      exact hy ((indicator_of_mem he _).trans hz)
    have hmem := hf (subset_tsupport _ hm)
    have hcoord := ((mem_chart_compact_iff I x L hL _).1 hmem).2
    rw [(extChartAt I x).right_inv he] at hcoord
    exact hcoord
  · exact (hy (indicator_of_notMem he _)).elim

/-- Take a manifold test supported inside a compact chart set to its
coordinates and extend it by zero on the coordinate space. -/
def toChartTest (f : ManifoldTestFunction I M)
    (hf : tsupport (f : M → ℂ) ⊆ (extChartAt I x).symm '' (L : Set E)) :
    𝓓_{L}(E, ℂ) := by
  refine ContDiffMapSupportedIn.of_support_subset (f := restrictChartFun I x f)
    (?_ : ContDiff ℝ ∞ _) (support_restrictChartFun I x L hL f hf)
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hopen := isOpen_extChartAt_target (I := I) x
  by_cases hy : y ∈ (extChartAt I x).target
  · have hsmooth := f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
    refine ((hsmooth.contDiffOn y hy).contDiffAt (hopen.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [L.isCompact.isClosed.isOpen_compl.mem_nhds (fun h => hy (hL h))] with z hz
    exact notMem_support.mp (fun h => hz (support_restrictChartFun I x L hL f hf h))

theorem ofChartTest_toChartTest (f : ManifoldTestFunction I M)
    (hf : tsupport (f : M → ℂ) ⊆ (extChartAt I x).symm '' (L : Set E)) :
    ofChartTest I x L hL (toChartTest I x L hL f hf) = f := by
  apply Subtype.ext
  funext p
  rw [ofChartTest_apply]
  by_cases hp : p ∈ (extChartAt I x).source
  · rw [indicator_of_mem hp]
    change restrictChartFun I x f (extChartAt I x p) = (f : M → ℂ) p
    rw [restrictChartFun, indicator_of_mem ((extChartAt I x).map_source hp), comp_apply,
      (extChartAt I x).left_inv hp]
  · rw [indicator_of_notMem hp]
    exact (image_eq_zero_of_notMem_tsupport (fun h =>
      hp ((mem_chart_compact_iff I x L hL p).1 (hf h)).1)).symm

omit [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
theorem chartDerivativeSup_nonneg (L' : Set E) (j : ℕ) (f : ManifoldTestFunction I M) :
    0 ≤ chartDerivativeSup I x L' j f :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

omit [T2Space M] in
/-- The Euclidean seminorm of the test in coordinates is bounded by the
supremum of its chart derivative on the prescribed compact set. -/
theorem seminorm_toChartTest_le (f : ManifoldTestFunction I M)
    (hf : tsupport (f : M → ℂ) ⊆ (extChartAt I x).symm '' (L : Set E)) (j : ℕ) :
    ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ L j (toChartTest I x L hL f hf) ≤
      chartDerivativeSup I x (L : Set E) j f := by
  let e := extChartAt I x
  let g := toChartTest I x L hL f hf
  have heq : EqOn (g : E → ℂ) ((f : M → ℂ) ∘ e.symm) e.target := by
    intro y hy
    exact indicator_of_mem hy _
  have hderiv (y : E) (hy : y ∈ e.target) :
      iteratedFDeriv ℝ j (g : E → ℂ) y =
        iteratedFDerivWithin ℝ j ((f : M → ℂ) ∘ e.symm) e.target y := by
    exact ((iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := (g : E → ℂ)) j
      (isOpen_extChartAt_target (I := I) x)) hy).symm.trans
        (iteratedFDerivWithin_congr heq hy j)
  have hBdd : BddAbove
      ((fun y => ‖iteratedFDerivWithin ℝ j ((f : M → ℂ) ∘ e.symm) e.target y‖) '' (L : Set E)) := by
    refine ⟨N[ℂ]_{L, j} g, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change ‖iteratedFDerivWithin ℝ j ((f : M → ℂ) ∘ e.symm) e.target y‖ ≤ N[ℂ]_{L, j} g
    rw [← hderiv y (hL hy)]
    exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ
    (chartDerivativeSup_nonneg I x (L : Set E) j f) j g).2
  intro y hy
  rw [hderiv y (hL hy)]
  exact le_csSup hBdd ⟨y, hy, rfl⟩

end Langlands.Analysis.ManifoldTestFunction
