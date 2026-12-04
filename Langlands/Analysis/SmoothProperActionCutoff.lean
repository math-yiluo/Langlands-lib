import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Smooth orbit cutoffs on open subsets -/

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} [MulAction Γ U]

/-- The locally finite translates of a normalized smooth cutoff on an open subset. -/
structure SmoothOrbitCutoff (Γ : Type*) [Group Γ] (U : Set E) [MulAction Γ U] where
  weight : Γ → E → ℝ
  smooth : ∀ g, ContDiffOn ℝ ∞ (weight g) U
  locallyFiniteSupport : ∀ x ∈ U, ∃ s : Finset Γ,
    ∀ᶠ y in 𝓝 x, support (fun g => weight g y) ⊆ (s : Set Γ)
  equivariant : ∀ (g h : Γ) (x : U), weight (g * h) x = weight g (h • x : U)
  sum_eq_one : ∀ x ∈ U, (∑ᶠ g, weight g x) = 1
  zero_outside : ∀ g x, x ∉ U → weight g x = 0

omit [Group Γ] [MulAction Γ U] in
theorem contDiffOn_finsum_of_eventually_support_subset
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : IsOpen U) {f : Γ → E → F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hs : ∀ x ∈ U, ∃ s : Finset Γ, ∀ᶠ y in 𝓝 x, support (fun i => f i y) ⊆ (s : Set Γ)) :
    ContDiffOn ℝ ∞ (fun x => ∑ᶠ i, f i x) U := by
  intro x hx
  obtain ⟨s, hs⟩ := hs x hx
  apply ContDiffAt.contDiffWithinAt
  exact (ContDiffAt.sum fun i _ => (hf i).contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
    (hs.mono fun y hy => finsum_eq_sum_of_support_subset _ hy)

variable [FiniteDimensional ℝ E]

/-- A properly discontinuous action with a compact set meeting every orbit admits
smooth cutoff weights. The action maps are given by smooth ambient coordinates on `U`. -/
theorem nonempty_smoothOrbitCutoff (hU : IsOpen U) [ProperlyDiscontinuousSMul Γ U]
    (φ : Γ → E → E) (hφ : ∀ g, ContDiffOn ℝ ∞ (φ g) U)
    (hφ_apply : ∀ (g : Γ) (x : U), φ g x = (g • x : U).val)
    (C : Set U) (hC : IsCompact C) (hcover : ∀ x : U, ∃ g : Γ, g • x ∈ C) :
    Nonempty (SmoothOrbitCutoff Γ U) := by
  classical
  let Co : Set E := Subtype.val '' C
  have hCo : IsCompact Co := hC.image continuous_subtype_val
  have hCoU : Co ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
  obtain ⟨O, hO, hCoO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hCo hU hCoU
  obtain ⟨b, hb, hb₀, hbO, hbC⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hO hCo.isClosed hCoO
  let B : Set U := Subtype.val ⁻¹' closure O
  have hB : IsCompact B := Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by
    rwa [image_preimage_eq_of_subset (by simpa only [Subtype.range_val] using hOU)])
  let f (g : Γ) (x : E) := if x ∈ U then b (φ g x) else 0
  have hf (g : Γ) : ContDiffOn ℝ ∞ (f g) U :=
    (hb.comp_contDiffOn (hφ g)).congr fun x hx => ite_eq_left hx
  have hf_apply (g : Γ) (x : U) : f g x = b (g • x : U).val := by
    change (if (x : E) ∈ U then b (φ g x) else 0) = _
    rw [ite_eq_left x.property, hφ_apply]
  have hf_loc (x : E) (hx : x ∈ U) : ∃ s : Finset Γ,
      ∀ᶠ y in 𝓝 x, support (fun i => f i y) ⊆ (s : Set Γ) := by
    let x' : U := ⟨x, hx⟩
    have : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
    obtain ⟨D, hDc, hDn⟩ := exists_compact_mem_nhds x'
    obtain ⟨N, hN, hND⟩ := (mem_nhds_subtype U x' D).mp hDn
    have hfin : {g : Γ | ((g • ·) '' D ∩ B).Nonempty}.Finite :=
      finite_disjoint_inter_image hDc hB
    refine ⟨hfin.toFinset, ?_⟩
    filter_upwards [hN, hU.mem_nhds hx] with y hy hyU
    intro g hg
    rw [hfin.coe_toFinset]
    let y' : U := ⟨y, hyU⟩
    have hb' : (g • y' : U).val ∈ O := by
      rw [← hbO, mem_support, ← hf_apply]
      exact hg
    exact ⟨g • y', ⟨y', hND hy, rfl⟩, subset_closure hb'⟩
  have hf_fin (x : E) (hx : x ∈ U) : HasFiniteSupport (fun g => f g x) := by
    obtain ⟨s, hs⟩ := hf_loc x hx
    exact s.finite_toSet.subset hs.self_of_nhds
  let T (x : E) := ∑ᶠ g, f g x
  have hT : ContDiffOn ℝ ∞ T U := contDiffOn_finsum_of_eventually_support_subset hU hf hf_loc
  have hTpos (x : E) (hx : x ∈ U) : 0 < T x := by
    refine finsum_pos (fun g => ?_) (?_) (hf_fin x hx)
    · simpa only [f, ite_eq_left hx] using (hb₀ (mem_range_self (φ g x))).1
    · obtain ⟨g, hg⟩ := hcover ⟨x, hx⟩
      refine ⟨g, ?_⟩
      rw [show f g x = b (g • (⟨x, hx⟩ : U) : U).val from hf_apply g ⟨x, hx⟩,
        (hbC _).mp ⟨_, hg, rfl⟩]
      exact zero_lt_one
  have hf_eq (g h : Γ) (x : U) : f (g * h) x = f g (h • x : U) := by
    simp only [hf_apply, mul_smul]
  have hT_eq (h : Γ) (x : U) : T (h • x : U) = T x := by
    change (∑ᶠ g, f g (h • x : U)) = ∑ᶠ g, f g x
    simp_rw [← hf_eq]
    exact finsum_comp_equiv (Equiv.mulRight h) (f := fun g => f g x)
  refine ⟨{
    weight := fun g x => f g x / T x
    smooth := fun g => (hf g).div hT (fun x hx => (hTpos x hx).ne')
    locallyFiniteSupport := fun x hx => ?_
    equivariant := fun g h x => by rw [hf_eq, hT_eq]
    sum_eq_one := fun x hx => ?_
    zero_outside := fun g x hx => by simp [f, hx] }⟩
  · obtain ⟨s, hs⟩ := hf_loc x hx
    refine ⟨s, hs.mono fun y hy g hg => hy ?_⟩
    exact fun hz => hg (by simp [hz])
  · simp_rw [div_eq_mul_inv]
    rw [← finsum_mul]
    exact mul_inv_cancel₀ (hTpos x hx).ne'

end Langlands.Analysis
