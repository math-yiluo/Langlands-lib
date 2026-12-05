import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Separation.Regular

/-!
# Pure tensor decompositions with prescribed supports

A test function on a finite product `∏ X_i` of locally compact, Hausdorff, totally disconnected
spaces whose nonzero values lie in a product `∏ U_i` of open sets is a finite linear combination
of pure tensors `⊗ f_i` whose factors `f_i` vanish outside `U_i`
(`exists_piTensor_decomposition_of_support`).

The module also defines the product `cutoff hV f` of a test function with the indicator of a
clopen set `V`, the corresponding multiplication on a product (`piTensor_cutoff`), and the
submodule `supportedIn U` of test functions vanishing outside a set `U`.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.SchwartzBruhat

open Set Topology

universe u v

section Cutoff

variable {X : Type v} [TopologicalSpace X]

/-- The product of a test function with the indicator of a clopen set `V`, as a test
function. -/
def cutoffFun {V : Set X} (hV : IsClopen V) (f : SchwartzBruhat X) : SchwartzBruhat X :=
  ⟨V.indicator f,
    (LocallyConstant.indicator ⟨f, f.locallyConstant⟩ hV).isLocallyConstant,
    f.hasCompactSupport.mono fun x hx => by
      by_contra h
      exact hx (indicator_apply_eq_zero.mpr fun _ => by simpa using h)⟩

/-- The values of `cutoffFun hV f` are those of the indicator of `V` times `f`. -/
theorem cutoffFun_apply {V : Set X} (hV : IsClopen V) (f : SchwartzBruhat X) (x : X) :
    cutoffFun hV f x = V.indicator f x := rfl

/-- The product of a test function with the indicator of a clopen set `V`. -/
def cutoff {V : Set X} (hV : IsClopen V) : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat X where
  toFun := cutoffFun hV
  map_add' f g := by
    apply Subtype.ext
    funext x
    change V.indicator (fun y => f y + g y) x = V.indicator f x + V.indicator g x
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change V.indicator (fun y => c * f y) x = c * V.indicator f x
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, mul_zero]

@[simp]
theorem cutoff_apply {V : Set X} (hV : IsClopen V) (f : SchwartzBruhat X) (x : X) :
    cutoff hV f x = V.indicator f x := rfl

/-- A cut-off function vanishes outside the clopen set. -/
theorem mem_of_cutoff_ne_zero {V : Set X} (hV : IsClopen V) (f : SchwartzBruhat X) {x : X}
    (hx : cutoff hV f x ≠ 0) : x ∈ V :=
  mem_of_indicator_ne_zero hx

/-- Cutting off by a clopen set containing the nonzero values does not change a function. -/
theorem cutoff_eq_self {V : Set X} (hV : IsClopen V) (f : SchwartzBruhat X)
    (hf : ∀ x, f x ≠ 0 → x ∈ V) : cutoff hV f = f := by
  apply Subtype.ext
  funext x
  change V.indicator f x = f x
  by_cases hx : x ∈ V
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    by_contra h
    exact hx (hf x (Ne.symm h))

end Cutoff

section Supported

variable {X : Type v} [TopologicalSpace X]

/-- The test functions whose nonzero values lie in `U`. -/
def supportedIn (U : Set X) : Submodule ℂ (SchwartzBruhat X) where
  carrier := {f | ∀ x, f x ≠ 0 → x ∈ U}
  add_mem' {f g} hf hg x hx := by
    by_contra h
    exact hx (show f x + g x = 0 by
      rw [not_imp_comm.mp (hf x) h, not_imp_comm.mp (hg x) h, add_zero])
  zero_mem' x hx := absurd rfl hx
  smul_mem' c f hf x hx := by
    by_contra h
    exact hx (show c * f x = 0 by rw [not_imp_comm.mp (hf x) h, mul_zero])

/-- Membership in `supportedIn U`. -/
theorem mem_supportedIn {U : Set X} {f : SchwartzBruhat X} :
    f ∈ supportedIn U ↔ ∀ x, f x ≠ 0 → x ∈ U :=
  Iff.rfl

end Supported

section Box

variable {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)]

/-- A finite product of clopen sets is clopen. -/
theorem isClopen_univ_pi {V : ∀ i, Set (X i)} (hV : ∀ i, IsClopen (V i)) :
    IsClopen (Set.pi univ V) :=
  ⟨isClosed_set_pi fun i _ => (hV i).isClosed,
    isOpen_set_pi finite_univ fun i _ => (hV i).isOpen⟩

/-- Cutting off a pure tensor by a clopen box cuts off each factor. -/
theorem piTensor_cutoff {V : ∀ i, Set (X i)} (hV : ∀ i, IsClopen (V i))
    (f : ∀ i, SchwartzBruhat (X i)) :
    cutoff (isClopen_univ_pi hV) (piTensor f) = piTensor fun i => cutoff (hV i) (f i) := by
  classical
  apply Subtype.ext
  funext x
  change (Set.pi univ V).indicator (fun y => ∏ i, f i (y i)) x =
    ∏ i, (V i).indicator (f i) (x i)
  by_cases hx : x ∈ Set.pi univ V
  · rw [indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
  · rw [indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ V i := by simpa [Set.mem_pi] using hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

end Box

section Decomposition

/-- In a zero-dimensional space, a compact subset of an open set lies in a clopen subset of the
open set. -/
theorem exists_isClopen_between {X : Type v} [TopologicalSpace X] [ZeroDimensionalSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ K ⊆ V ∧ V ⊆ U := by
  choose V hV using fun z : K => exists_isClopen_mem_of_isOpen hU (hKU z.property)
  have hcover : K ⊆ ⋃ z, V z := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, (hV ⟨z, hz⟩).2.1⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover V (fun z => (hV z).1.isOpen) hcover
  exact ⟨⋃ i ∈ I, V i, I.finite_toSet.isClopen_biUnion fun i _ => (hV i).1, hI,
    iUnion₂_subset fun i _ => (hV i).2.2⟩

/-- The closed support of a test function is its support: since the function is locally
constant, the set of its nonzero values is closed. -/
theorem tsupport_eq_support {X : Type v} [TopologicalSpace X] (f : SchwartzBruhat X) :
    tsupport f = Function.support f := by
  apply closure_eq_iff_isClosed.mpr
  have h := (f.locallyConstant.isClopen_fiber 0).isOpen
  exact isClosed_compl_iff.mpr h

variable {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
  [∀ i, T2Space (X i)] [∀ i, LocallyCompactSpace (X i)] [∀ i, TotallyDisconnectedSpace (X i)]

/-- A test function on `∏ X_i` whose nonzero values lie in a product `∏ U_i` of open sets is a
finite linear combination of pure tensors whose factors vanish outside the `U_i`. -/
theorem exists_piTensor_decomposition_of_support (F : SchwartzBruhat (∀ i, X i))
    (U : ∀ i, Set (X i)) (hU : ∀ i, IsOpen (U i)) (hF : ∀ x, F x ≠ 0 → ∀ i, x i ∈ U i) :
    ∃ (s : Finset (∀ i, SchwartzBruhat (X i))) (c : (∀ i, SchwartzBruhat (X i)) → ℂ)
      (g : (∀ i, SchwartzBruhat (X i)) → ∀ i, SchwartzBruhat (X i)),
      F = ∑ f ∈ s, c f • piTensor (g f) ∧ ∀ f i y, g f i y ≠ 0 → y ∈ U i := by
  classical
  let K (i : ι) : Set (X i) := (fun x : ∀ j, X j => x i) '' tsupport F
  have hK (i : ι) : IsCompact (K i) := F.hasCompactSupport.image (continuous_apply i)
  have hKU (i : ι) : K i ⊆ U i := by
    rintro _ ⟨x, hx, rfl⟩
    rw [tsupport_eq_support] at hx
    exact hF x hx i
  choose V hVc hKV hVU using fun i => exists_isClopen_between (hK i) (hU i) (hKU i)
  have hFcut : cutoff (isClopen_univ_pi hVc) F = F := by
    apply cutoff_eq_self
    intro x hx i _
    apply hKV i
    exact ⟨x, subset_tsupport _ hx, rfl⟩
  have hspan : F ∈ Submodule.span ℂ (Set.range (piTensor (X := X))) := by
    rw [span_piTensor]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨c.support, c, fun f i => cutoff (hVc i) (f i), ?_, ?_⟩
  · conv_lhs => rw [← hFcut, ← hc]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, piTensor_cutoff]
  · intro f i y hy
    exact hVU i (mem_of_cutoff_ne_zero (hVc i) (f i) hy)

end Decomposition

end Langlands.HarmonicAnalysis.SchwartzBruhat
