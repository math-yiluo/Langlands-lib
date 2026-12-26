import Langlands.Stabilization.Ordinary.Spectral.LatticeSmoothing
import Mathlib.Analysis.Normed.Group.Quotient

/-! # Rapid decay and smoothing on quotients of discrete height groups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Filter
open scoped SchwartzMap

namespace Langlands.Stabilization.Ordinary.Spectral

/-- Coefficient functions with polynomial decay of every order. The quotient of
an integral lattice may have torsion, so no embedding as a lattice is required. -/
def rapidSequences (Q : Type*) [SeminormedAddCommGroup Q] : Submodule ℂ (Q → ℂ) where
  carrier := {a | ∀ k : ℕ, ∃ C : ℝ, ∀ i, ‖a i‖ * (1 + ‖i‖) ^ k ≤ C}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb k
    obtain ⟨A, hA⟩ := ha k
    obtain ⟨B, hB⟩ := hb k
    refine ⟨A + B, fun i => ?_⟩
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
    rw [add_mul]
    exact add_le_add (hA i) (hB i)
  smul_mem' := by
    intro c a ha k
    obtain ⟨A, hA⟩ := ha k
    refine ⟨‖c‖ * A, fun i => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA i) (norm_nonneg _)

theorem mem_rapidSequences_of_finite {Q : Type*} [SeminormedAddCommGroup Q] {a : Q → ℂ}
    (h : (Function.support a).Finite) : a ∈ rapidSequences Q := by
  classical
  intro k
  let w (i : Q) := ‖a i‖ * (1 + ‖i‖) ^ k
  refine ⟨∑ i ∈ h.toFinset, w i, fun i => ?_⟩
  by_cases hi : a i = 0
  · simp only [hi, norm_zero, zero_mul]
    exact Finset.sum_nonneg (fun j _ => by unfold w; positivity)
  · exact Finset.single_le_sum (f := w) (fun j _ => by unfold w; positivity)
      (h.mem_toFinset.mpr hi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L] {P : AddSubgroup L}

theorem Rapid.fibre_decay {a : L → ℂ} (ha : Rapid (L := L.toIntSubmodule) a)
    {I : (L ⧸ P) → Type*} (e : ∀ x, I x → L) (he : ∀ x, Function.Injective (e x))
    (hq : ∀ x i, QuotientAddGroup.mk (e x i) = x)
    {b : ∀ x, I x → ℂ} (hb : ∀ x i, ‖b x i‖ ≤ ‖a (e x i)‖) :
    (∀ x, Summable (b x)) ∧ (fun x => ∑' i, b x i) ∈ rapidSequences (L ⧸ P) := by
  let _ : DiscreteTopology L.toIntSubmodule := inferInstanceAs (DiscreteTopology L)
  have h0 : Summable (fun l : L => ‖a l‖) := by
    have hm := ha.moments 0
    simp only [pow_zero, mul_one] at hm
    exact hm
  have hs (x) : Summable (fun i => ‖b x i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb x) (h0.comp_injective (he x))
  refine ⟨fun x => (hs x).of_norm, ?_⟩
  intro k
  let w (l : L) := ‖a l‖ * (1 + ‖l‖) ^ k
  have hw : Summable w := ha.moments k
  refine ⟨∑' l, w l, fun x => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hs x)) (by positivity)).trans ?_
  rw [← tsum_mul_right]
  refine le_trans ?_ (tsum_comp_le_tsum_of_inj hw (fun l => by unfold w; positivity) (he x))
  apply ((hs x).mul_right _).tsum_le_tsum _ (hw.comp_injective (he x))
  intro i
  have hn : ‖x‖ ≤ ‖e x i‖ := by
    conv_lhs => rw [← hq x i]
    exact QuotientAddGroup.norm_mk_le_norm
  exact mul_le_mul (hb x i) (pow_le_pow_left₀ (by positivity) (by gcongr) k)
    (by positivity) (norm_nonneg _)

/-- A quotient class has representatives within one of its quotient norm. Choosing one
per class bounds every absolute moment by a convergent sum on the original lattice. -/
theorem quotient_moments {a : (L ⧸ P) → ℂ} (ha : a ∈ rapidSequences (L ⧸ P)) (k : ℕ) :
    Summable fun x => ‖a x‖ * (1 + ‖x‖) ^ k := by
  let _ : DiscreteTopology L.toIntSubmodule := inferInstanceAs (DiscreteTopology L)
  choose s hs hn using fun x : L ⧸ P => QuotientAddGroup.exists_norm_mk_lt x zero_lt_one
  have hi : Function.Injective s := fun x y h => by rw [← hs x, h, hs y]
  let n := Module.finrank ℤ L.toIntSubmodule + 1
  obtain ⟨C, hC⟩ := ha (k + n)
  have hL : Summable (fun i : L => ‖i‖⁻¹ ^ n) :=
    ZLattice.summable_norm_pow_inv L.toIntSubmodule n (Nat.lt_succ_self _)
  refine Summable.of_norm_bounded_eventually ((hL.comp_injective hi).mul_left C) ?_
  filter_upwards [hi.tendsto_cofinite.eventually (eventually_cofinite_ne (0 : L))] with x hx
  change ‖‖a x‖ * (1 + ‖x‖) ^ k‖ ≤ C * ‖s x‖⁻¹ ^ n
  rw [Real.norm_of_nonneg (by positivity), inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) n), mul_assoc]
  refine le_trans ?_ (hC x)
  rw [pow_add _ k n]
  have hn' : ‖s x‖ ≤ 1 + ‖x‖ := (hn x).le.trans_eq (add_comm _ _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn' n) (show 0 ≤ (1 + ‖x‖) ^ k by positivity))
    (norm_nonneg _)

theorem quotient_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : (L ⧸ P) → ℂ} (ha : a ∈ rapidSequences (L ⧸ P))
    (F : E →L[ℝ] V) (z : (L ⧸ P) → V) (hz : ∀ i : L, z (QuotientAddGroup.mk i) = F i)
    (g : 𝓢(V, ℂ)) : ∃ h : 𝓢(V, ℂ), ∀ x, h x = ∑' i, a i * g (x - z i) := by
  apply schwartz_translates g z a
  intro k
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((quotient_moments ha k).mul_left ((1 + ‖F‖) ^ k))
  intro x
  obtain ⟨i, hi, hn⟩ := QuotientAddGroup.exists_norm_mk_lt x zero_lt_one
  have hp : ‖z x‖ ≤ ‖F‖ * ‖i‖ := by rw [← hi, hz]; exact F.le_opNorm i
  have he : 1 + ‖z x‖ ≤ (1 + ‖F‖) * (1 + ‖x‖) := by
    nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_left hn.le (norm_nonneg F)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he k) (norm_nonneg _)).trans_eq
  rw [mul_pow]
  ring

end Langlands.Stabilization.Ordinary.Spectral
