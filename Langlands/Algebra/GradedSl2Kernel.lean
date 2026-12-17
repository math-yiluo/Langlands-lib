import Langlands.Algebra.GradedSl2SplittingProof
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.LinearCombination

/-! # Kernels of nonzero elements of a graded sl₂ triple

Let `E`, `F` act on a finite-dimensional graded vector space `V = ⨁ₙ Aₙ` as in
`Langlands.Algebra.IsGradedSl2`, so that `H = EF - FE` acts by `2n` on `Aₙ`. For every field
extension `K` of `k` and `a, b, c ∈ K` not all zero, the kernel of `aE + bH + cF` on `K ⊗ V` has
dimension at most `dim A₀` (`IsGradedSl2.finrank_ker_baseChange_le`).

The proof compares leading terms along the filtration `⨆_{n ≤ N} Aₙ`: if `a ≠ 0` the leading
part of a kernel vector is killed by `E`, so `dim ker ≤ dim ker E = dim A₀`; if `a = 0 ≠ c` the
same argument applies to the reversed grading; if `a = c = 0` the kernel is `A₀`.
-/

universe u v w

open Module TensorProduct

namespace Langlands.Algebra

section Leading

variable {K : Type w} [Field K] {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- **Leading-term comparison.** Let `G` be a filtration of `U` with `G N = B N ⊔ G (N - 1)`,
starting at `⊥` and ending at `⊤`. If every kernel vector `x + w` of `T` with `x ∈ B N` and
`w ∈ G (N - 1)` has the same leading part `x` as a vector `x + w'` of `W` with
`w' ∈ G (N - 1)`, then `dim ker T ≤ dim W`. -/
theorem finrank_ker_le_of_leading (B G : ℤ → Submodule K U) {N₀ N₁ : ℤ} (h01 : N₀ ≤ N₁)
    (hG : ∀ N, G N = B N ⊔ G (N - 1)) (hbot : G N₀ = ⊥) (htop : G N₁ = ⊤)
    (T : Module.End K U) (W : Submodule K U)
    (hlead : ∀ N x w, x ∈ B N → w ∈ G (N - 1) → T (x + w) = 0 →
      ∃ w' ∈ G (N - 1), x + w' ∈ W) :
    finrank K (LinearMap.ker T) ≤ finrank K W := by
  have key : ∀ j : ℕ,
      finrank K ↥(LinearMap.ker T ⊓ G (N₀ + j)) ≤ finrank K ↥(W ⊓ G (N₀ + j)) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.cast_zero, add_zero, hbot, inf_bot_eq, inf_bot_eq]
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      generalize N₀ + j = N at ih ⊢
      have hGs : G (N + 1) = B (N + 1) ⊔ G N := by rw [hG (N + 1), add_sub_cancel_right]
      have hm : G N ≤ G (N + 1) := hGs ▸ le_sup_right
      have e1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T ⊓ G (N + 1)) (G N)
      have e2 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ G (N + 1)) (G N)
      rw [inf_assoc, inf_eq_right.2 hm] at e1 e2
      have hle : LinearMap.ker T ⊓ G (N + 1) ⊔ G N ≤ W ⊓ G (N + 1) ⊔ G N := by
        refine sup_le (fun v hv => ?_) le_sup_right
        obtain ⟨hvT, hvG⟩ := hv
        rw [hGs] at hvG
        obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.1 hvG
        obtain ⟨w', hw', hxw'⟩ := hlead (N + 1) x w hx (by rwa [add_sub_cancel_right])
          (LinearMap.mem_ker.1 hvT)
        rw [add_sub_cancel_right] at hw'
        have hxG : x + w' ∈ G (N + 1) := hGs ▸ Submodule.add_mem_sup hx hw'
        have hsplit : x + w = (x + w') + (w - w') := by abel
        rw [hsplit]
        exact Submodule.add_mem_sup ⟨hxw', hxG⟩ (sub_mem hw hw')
      have hle' := Submodule.finrank_mono hle
      omega
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h01)
  have := key j
  rw [show N₀ + (j : ℤ) = N₁ by omega, htop, inf_top_eq, inf_top_eq] at this
  exact this

end Leading

section BaseChange

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  (K : Type w) [Field K] [Algebra k K]

/-- Base change of submodules commutes with suprema of two submodules. -/
theorem baseChange_sup_eq (p q : Submodule k V) :
    (p ⊔ q).baseChange K = p.baseChange K ⊔ q.baseChange K := by
  refine le_antisymm ?_
    (sup_le (Submodule.baseChange_mono K le_sup_left) (Submodule.baseChange_mono K le_sup_right))
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
  simp only [TensorProduct.mk_apply, TensorProduct.tmul_add]
  exact Submodule.add_mem_sup (Submodule.tmul_mem_baseChange_of_mem 1 hx)
    (Submodule.tmul_mem_baseChange_of_mem 1 hy)

/-- Base change along a field extension preserves the dimension of a submodule. -/
theorem finrank_baseChange_submodule (p : Submodule k V) :
    finrank K (p.baseChange K) = finrank k p := by
  have hinj : Function.Injective (p.subtype.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ p.injective_subtype
  rw [Submodule.baseChange, LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange]

/-- The image of a base-changed map is the base change of the image. -/
theorem range_baseChange_eq {V' : Type*} [AddCommGroup V'] [Module k V'] (f : V →ₗ[k] V') :
    LinearMap.range (f.baseChange K) = (LinearMap.range f).baseChange K := by
  have hf : f = (LinearMap.range f).subtype ∘ₗ f.rangeRestrict := rfl
  conv_lhs => rw [hf, LinearMap.baseChange_comp]
  rw [LinearMap.range_comp_of_range_eq_top]
  · rfl
  · exact LinearMap.range_eq_top.2 (LinearMap.baseChange_surjective K f.surjective_rangeRestrict)

/-- Base change along a field extension preserves the dimension of the kernel. -/
theorem finrank_ker_baseChange [FiniteDimensional k V] (f : Module.End k V) :
    finrank K (LinearMap.ker (f.baseChange K)) = finrank k (LinearMap.ker f) := by
  have h1 := (f.baseChange K).finrank_range_add_finrank_ker
  have h2 := f.finrank_range_add_finrank_ker
  rw [range_baseChange_eq, finrank_baseChange_submodule, Module.finrank_baseChange] at h1
  omega

variable {K}

/-- A map sending `p` into `q` sends the base change of `p` into the base change of `q`. -/
theorem baseChange_mem_of_mapsTo {p q : Submodule k V} {f : Module.End k V}
    (hf : ∀ x ∈ p, f x ∈ q) {y : K ⊗[k] V} (hy : y ∈ p.baseChange K) :
    f.baseChange K y ∈ q.baseChange K := by
  have hle : p.baseChange K ≤ (q.baseChange K).comap (f.baseChange K) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [TensorProduct.mk_apply, SetLike.mem_coe, Submodule.mem_comap,
      LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (hf x hx)
  exact hle hy

/-- A map acting by a scalar on `p` acts by the same scalar on its base change. -/
theorem baseChange_apply_of_eq_smul {p : Submodule k V} {f : Module.End k V} {μ : k}
    (hf : ∀ x ∈ p, f x = μ • x) {y : K ⊗[k] V} (hy : y ∈ p.baseChange K) :
    f.baseChange K y = algebraMap k K μ • y := by
  have hle : p.baseChange K ≤
      LinearMap.ker (f.baseChange K - algebraMap k K μ • LinearMap.id) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [TensorProduct.mk_apply, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply, hf x hx,
      TensorProduct.tmul_smul, algebraMap_smul, sub_self]
  have := LinearMap.mem_ker.1 (hle hy)
  simpa [sub_eq_zero] using this

end BaseChange

namespace IsGradedSl2

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {A : ℤ → Submodule k V} {E F : Module.End k V} {d : ℕ}

/-- The filtration by degree: the sum of the graded pieces of degree at most `N`. -/
def filt (A : ℤ → Submodule k V) (N : ℤ) : Submodule k V := ⨆ (n : ℤ) (_ : n ≤ N), A n

theorem le_filt {n N : ℤ} (h : n ≤ N) : A n ≤ filt A N := le_iSup₂_of_le n h le_rfl

theorem filt_succ (N : ℤ) : filt A N = A N ⊔ filt A (N - 1) := by
  refine le_antisymm (iSup₂_le fun n hn => ?_) (sup_le (le_filt le_rfl) (iSup₂_le fun n hn =>
    le_filt (by omega)))
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_sup_left
  · exact le_sup_of_le_right (le_filt (by omega))

theorem filt_eq_bot (h : IsGradedSl2 A E F d) : filt A (-((d : ℤ) + 1)) = ⊥ :=
  eq_bot_iff.2 (iSup₂_le fun n hn => (h.bounded n (by omega)).le)

theorem filt_eq_top (h : IsGradedSl2 A E F d) : filt A d = ⊤ := by
  rw [eq_top_iff, ← h.total]
  refine iSup_le fun n => ?_
  by_cases hn : n ≤ d
  · exact le_filt hn
  · rw [h.bounded n (by omega)]
    exact bot_le

theorem disjoint_filt (h : IsGradedSl2 A E F d) (N : ℤ) : Disjoint (A (N + 1)) (filt A N) :=
  (h.independent (N + 1)).mono_right (iSup₂_le fun n hn => le_iSup₂_of_le n (by omega) le_rfl)

theorem raise_mem_filt (h : IsGradedSl2 A E F d) {N : ℤ} {x : V} (hx : x ∈ filt A N) :
    E x ∈ filt A (N + 1) := by
  have hle : filt A N ≤ (filt A (N + 1)).comap E :=
    iSup₂_le fun n hn y hy => le_filt (by omega) (h.raise n y hy)
  exact hle hx

theorem lower_mem_filt (h : IsGradedSl2 A E F d) {N : ℤ} {x : V} (hx : x ∈ filt A N) :
    F x ∈ filt A N := by
  have hle : filt A N ≤ (filt A N).comap F :=
    iSup₂_le fun n hn y hy => le_filt (by omega) (h.lower n y hy)
  exact hle hx

theorem comm_mem (h : IsGradedSl2 A E F d) {n : ℤ} {x : V} (hx : x ∈ A n) :
    (E * F - F * E) x ∈ A n := by
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h.comm n x hx]
  exact (A n).smul_mem _ hx

theorem comm_mem_filt (h : IsGradedSl2 A E F d) {N : ℤ} {x : V} (hx : x ∈ filt A N) :
    (E * F - F * E) x ∈ filt A N := by
  have hle : filt A N ≤ (filt A N).comap (E * F - F * E) :=
    iSup₂_le fun n hn y hy => le_filt hn (h.comm_mem hy)
  exact hle hx

variable (K : Type w) [Field K] [Algebra k K]

theorem filt_baseChange_succ (N : ℤ) :
    (filt A N).baseChange K = (A N).baseChange K ⊔ (filt A (N - 1)).baseChange K := by
  rw [← baseChange_sup_eq, ← filt_succ]

variable {K}

theorem disjoint_baseChange_filt [FiniteDimensional k V] (h : IsGradedSl2 A E F d) (N : ℤ) :
    Disjoint ((A (N + 1)).baseChange K) ((filt A N).baseChange K) := by
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq ((A (N + 1)).baseChange K)
    ((filt A N).baseChange K)
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (A (N + 1)) (filt A N)
  rw [← baseChange_sup_eq, finrank_baseChange_submodule, finrank_baseChange_submodule,
    finrank_baseChange_submodule] at e1
  rw [(h.disjoint_filt N).eq_bot, finrank_bot] at e2
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  omega

/-- The case `a ≠ 0`: the leading part of a kernel vector is killed by `E`. -/
theorem finrank_ker_baseChange_le_of_ne_zero [FiniteDimensional k V] (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (a b c : K) (ha : a ≠ 0) :
    finrank K (LinearMap.ker (a • E.baseChange K + b • (E * F - F * E).baseChange K +
      c • F.baseChange K)) ≤ finrank k (A 0) := by
  set T := a • E.baseChange K + b • (E * F - F * E).baseChange K + c • F.baseChange K with hT
  rw [← h.finrank_ker_raise hc, ← finrank_ker_baseChange K E]
  refine finrank_ker_le_of_leading (fun N => (A N).baseChange K)
    (fun N => (filt A N).baseChange K) (by omega : -((d : ℤ) + 1) ≤ d)
    (filt_baseChange_succ K) (by rw [h.filt_eq_bot, Submodule.baseChange_bot])
    (by rw [h.filt_eq_top, Submodule.baseChange_top]) T _ ?_
  intro N x w hx hw hT0
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [add_zero, LinearMap.mem_ker]
  have hAN : (A N).baseChange K ≤ (filt A N).baseChange K :=
    Submodule.baseChange_mono K (le_filt le_rfl)
  have hfilt : (filt A (N - 1)).baseChange K ≤ (filt A N).baseChange K :=
    Submodule.baseChange_mono K (iSup₂_le fun n hn => le_filt (A := A) (N := N) (by omega))
  have hEx : E.baseChange K x ∈ (A (N + 1)).baseChange K :=
    baseChange_mem_of_mapsTo (fun y hy => h.raise N y hy) hx
  have hHx : (E * F - F * E).baseChange K x ∈ (filt A N).baseChange K :=
    hAN (baseChange_mem_of_mapsTo (fun y hy => h.comm_mem hy) hx)
  have hFx : F.baseChange K x ∈ (filt A N).baseChange K :=
    hfilt (baseChange_mem_of_mapsTo
      (fun y hy => le_filt (A := A) (n := N - 1) (N := N - 1) le_rfl (h.lower N y hy)) hx)
  have hTw : T w ∈ (filt A N).baseChange K := by
    have hEw : E.baseChange K w ∈ (filt A N).baseChange K := by
      have := baseChange_mem_of_mapsTo (fun y hy => h.raise_mem_filt hy) hw
      rwa [sub_add_cancel] at this
    have hHw : (E * F - F * E).baseChange K w ∈ (filt A N).baseChange K :=
      hfilt (baseChange_mem_of_mapsTo (fun y hy => h.comm_mem_filt hy) hw)
    have hFw : F.baseChange K w ∈ (filt A N).baseChange K :=
      hfilt (baseChange_mem_of_mapsTo (fun y hy => h.lower_mem_filt hy) hw)
    simp only [hT, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (add_mem (Submodule.smul_mem _ a hEw) (Submodule.smul_mem _ b hHw))
      (Submodule.smul_mem _ c hFw)
  have hsplit : a • E.baseChange K x = T (x + w) -
      (b • (E * F - F * E).baseChange K x + c • F.baseChange K x + T w) := by
    simp only [hT, map_add, LinearMap.add_apply, LinearMap.smul_apply]
    abel
  have hmem : a • E.baseChange K x ∈ (filt A N).baseChange K := by
    rw [hsplit, hT0, zero_sub, neg_mem_iff]
    exact add_mem (add_mem (Submodule.smul_mem _ b hHx) (Submodule.smul_mem _ c hFx)) hTw
  have hzero : a • E.baseChange K x = 0 :=
    (disjoint_iff_inf_le.1 (h.disjoint_baseChange_filt N))
      ⟨Submodule.smul_mem _ a hEx, hmem⟩
  exact (smul_eq_zero.1 hzero).resolve_left ha

/-- The characteristic hypothesis makes `2n` nonzero for `0 < |n| ≤ d`. -/
theorem two_mul_intCast_ne_zero (hc : ringChar k = 0 ∨ 2 * d < ringChar k) {N : ℤ}
    (hN : N ≠ 0) (hNd : N.natAbs ≤ d) : (2 * (N : k)) ≠ 0 := by
  have hj := cast_ne_zero (k := k) hc (j := 2 * N.natAbs) (by omega) (by omega)
  rw [Nat.cast_mul, Nat.cast_two, ← Int.cast_natCast, Int.natCast_natAbs] at hj
  rcases abs_choice N with h' | h'
  · rwa [h'] at hj
  · rwa [h', Int.cast_neg, mul_neg, neg_ne_zero] at hj

/-- The case `a = c = 0`: the kernel of `bH` lies in the degree-zero piece. -/
theorem finrank_ker_baseChange_comm_le [FiniteDimensional k V] (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (b : K) (hb : b ≠ 0) :
    finrank K (LinearMap.ker (b • (E * F - F * E).baseChange K)) ≤ finrank k (A 0) := by
  rw [← finrank_baseChange_submodule K (A 0)]
  refine finrank_ker_le_of_leading (fun N => (A N).baseChange K)
    (fun N => (filt A N).baseChange K) (by omega : -((d : ℤ) + 1) ≤ d)
    (filt_baseChange_succ K) (by rw [h.filt_eq_bot, Submodule.baseChange_bot])
    (by rw [h.filt_eq_top, Submodule.baseChange_top]) _ _ ?_
  intro N x w hx hw hT0
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [add_zero]
  by_cases hN : N = 0
  · subst hN
    exact hx
  by_cases hNd : N.natAbs ≤ d
  swap
  · have hx0 : x ∈ (⊥ : Submodule k V).baseChange K := by
      rwa [← h.bounded N (by omega)]
    rw [Submodule.baseChange_bot, Submodule.mem_bot] at hx0
    rw [hx0]
    exact Submodule.zero_mem _
  have hHx : (E * F - F * E).baseChange K x = algebraMap k K (2 * (N : k)) • x :=
    baseChange_apply_of_eq_smul (p := A N) (f := E * F - F * E) (μ := 2 * (N : k)) (fun y hy => by
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h.comm N y hy]) hx
  have hHw : (E * F - F * E).baseChange K w ∈ (filt A (N - 1)).baseChange K :=
    baseChange_mem_of_mapsTo (fun y hy => h.comm_mem_filt hy) hw
  have hmem : (b * algebraMap k K (2 * (N : k))) • x ∈ (filt A (N - 1)).baseChange K := by
    have h1 : (b * algebraMap k K (2 * (N : k))) • x =
        -(b • (E * F - F * E).baseChange K w) := by
      rw [eq_neg_iff_add_eq_zero, mul_smul, ← hHx, ← smul_add, ← map_add]
      simpa using hT0
    rw [h1, neg_mem_iff]
    exact Submodule.smul_mem _ b hHw
  have hxN : x ∈ (A (N - 1 + 1)).baseChange K := by rwa [sub_add_cancel]
  have hzero : (b * algebraMap k K (2 * (N : k))) • x = 0 :=
    (disjoint_iff_inf_le.1 (h.disjoint_baseChange_filt (N - 1)))
      ⟨Submodule.smul_mem _ _ hxN, hmem⟩
  have hne : b * algebraMap k K (2 * (N : k)) ≠ 0 :=
    mul_ne_zero hb ((map_ne_zero_iff _ (algebraMap k K).injective).2
      (two_mul_intCast_ne_zero hc hN hNd))
  rw [(smul_eq_zero.1 hzero).resolve_left hne]
  exact Submodule.zero_mem _

variable (K) in
/-- **Kernels of nonzero elements of a graded sl₂ triple.** Over every field extension `K`, for
`a, b, c ∈ K` not all zero, the kernel of `aE + b[E, F] + cF` on `K ⊗ V` has dimension at most
`dim A₀`. -/
theorem finrank_ker_baseChange_le [FiniteDimensional k V] (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (a b c : K) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    finrank K (LinearMap.ker (a • E.baseChange K + b • (E * F - F * E).baseChange K +
      c • F.baseChange K)) ≤ finrank k (A 0) := by
  by_cases ha : a = 0
  · by_cases hc0 : c = 0
    · have hb : b ≠ 0 := by
        rcases habc with h' | h' | h'
        · exact absurd ha h'
        · exact h'
        · exact absurd hc0 h'
      subst ha hc0
      rw [zero_smul, zero_smul, zero_add, add_zero]
      exact h.finrank_ker_baseChange_comm_le hc b hb
    · subst ha
      have heq : (0 : K) • E.baseChange K + b • (E * F - F * E).baseChange K +
          c • F.baseChange K = c • F.baseChange K + (-b) • (F * E - E * F).baseChange K +
          (0 : K) • E.baseChange K := by
        have hneg : (F * E - E * F).baseChange K = -(E * F - F * E).baseChange K := by
          rw [← LinearMap.baseChange_neg, neg_sub]
        rw [hneg]
        refine LinearMap.ext fun y => ?_
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, zero_smul,
          zero_add, add_zero, smul_neg, neg_smul, neg_neg]
        abel
      rw [heq]
      exact (h.reverse.finrank_ker_baseChange_le_of_ne_zero hc c (-b) 0 hc0).trans_eq
        (congrArg (fun p : Submodule k V => finrank k p) (congrArg A neg_zero))
  · exact h.finrank_ker_baseChange_le_of_ne_zero hc a b c ha

end IsGradedSl2

end Langlands.Algebra
