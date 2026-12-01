import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralRecurrenceDecay

/-! # Uniform decay of the stable part of a coefficient sequence

Let `T` be an endomorphism and `y = y_w + y_s`, where `y_w` is killed by a product of factors
`X - μ` with `|μ| = 1` and `y_s` by a monic polynomial with roots of norm at most `r₀ < 1`.
The sequence `ℓ(T^n y_s)` decays geometrically, with a constant depending only on a degree
bound `D`, on `r₀` and on a bound for `ℓ(T^j y)` over a finite window of exponents `j`.
-/

noncomputable section

open Polynomial Filter Topology

namespace Langlands.HarishChandraSchwartz

universe v

section Window

variable {W : Type v} [AddCommGroup W] [Module ℂ W]

/-- Applying a product of factors `T - μ` with `|μ| ≤ 1` multiplies a window bound by at most
`2` per factor. -/
theorem norm_apply_aeval_prod_X_sub_C_le (T : Module.End ℂ W) (ℓ : W →ₗ[ℂ] ℂ) (x : W) :
    ∀ s : Multiset ℂ, (∀ μ ∈ s, ‖μ‖ ≤ 1) → ∀ (k : ℕ) (M : ℝ),
      (∀ j ≤ Multiset.card s, ‖ℓ ((T ^ (k + j)) x)‖ ≤ M) →
      ‖ℓ ((T ^ k) (aeval T (s.map fun μ => X - C μ).prod x))‖ ≤ 2 ^ Multiset.card s * M := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ k M hM
    simpa using hM 0 (le_refl _)
  | cons μ s ih =>
    intro hs k M hM
    have hμ : ‖μ‖ ≤ 1 := hs μ (Multiset.mem_cons_self μ s)
    have hs' : ∀ ν ∈ s, ‖ν‖ ≤ 1 := fun ν hν => hs ν (Multiset.mem_cons_of_mem hν)
    set z := aeval T (s.map fun μ => X - C μ).prod x with hz
    have happ : aeval T ((μ ::ₘ s).map fun μ => X - C μ).prod x = T z - μ • z := by
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply, ← hz]
      simp [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
    have hk1 : ‖ℓ ((T ^ (k + 1)) z)‖ ≤ 2 ^ Multiset.card s * M := by
      refine ih hs' (k + 1) M fun j hj => ?_
      have h := hM (j + 1) (by rw [Multiset.card_cons]; omega)
      rwa [show k + (j + 1) = k + 1 + j by omega] at h
    have hk0 : ‖ℓ ((T ^ k) z)‖ ≤ 2 ^ Multiset.card s * M :=
      ih hs' k M fun j hj => hM j (by rw [Multiset.card_cons]; omega)
    have hcomp : ℓ ((T ^ k) (T z - μ • z)) = ℓ ((T ^ (k + 1)) z) - μ * ℓ ((T ^ k) z) := by
      rw [map_sub, map_smul, map_sub, map_smul, pow_succ, Module.End.mul_apply, smul_eq_mul]
    rw [happ, hcomp, Multiset.card_cons, pow_succ]
    calc ‖ℓ ((T ^ (k + 1)) z) - μ * ℓ ((T ^ k) z)‖
        ≤ ‖ℓ ((T ^ (k + 1)) z)‖ + ‖μ‖ * ‖ℓ ((T ^ k) z)‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 2 ^ Multiset.card s * M + 1 * (2 ^ Multiset.card s * M) := by
          gcongr
      _ = 2 ^ Multiset.card s * 2 * M := by ring

end Window

section Inverse

/-- `∑_{j < J} (1/2)^{⌊j/Q⌋} ≤ 2Q`. -/
theorem sum_range_half_pow_div_le {Q : ℕ} (hQ : 1 ≤ Q) (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j / Q) ≤ 2 * Q := by
  have h1 : ∀ m, ∑ j ∈ Finset.range (Q * m), (1 / 2 : ℝ) ^ (j / Q) =
      Q * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hc : ∀ r ∈ Finset.range Q, (1 / 2 : ℝ) ^ ((Q * m + r) / Q) = (1 / 2) ^ m := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [Nat.mul_add_div (by omega : 0 < Q), Nat.div_eq_of_lt hr, add_zero]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j / Q)
      ≤ ∑ j ∈ Finset.range (Q * J), (1 / 2 : ℝ) ^ (j / Q) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun _ _ _ => by
          positivity
        nlinarith
    _ = Q * ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i := h1 J
    _ ≤ Q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (Nat.cast_nonneg _)
    _ = 2 * Q := by ring

/-- **Inverting one unitary factor.** If `v(k) = t(k+1) - μ t(k)` with `|μ| = 1`, `t → 0` and
`|v(k)| ≤ B (1/2)^{⌊k/Q⌋}`, then `|t(k)| ≤ 2 Q B (1/2)^{⌊k/Q⌋}`: indeed
`t(k) = -∑_{j ≥ 0} μ^{-j-1} v(k+j)`. -/
theorem norm_le_of_forwardDifference_le {t v : ℕ → ℂ} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hv : ∀ k, v k = t (k + 1) - μ * t k) (ht : Tendsto t atTop (𝓝 0))
    {Q : ℕ} (hQ : 1 ≤ Q) {B : ℝ} (hB : ∀ k, ‖v k‖ ≤ B * (1 / 2) ^ (k / Q)) (k : ℕ) :
    ‖t k‖ ≤ 2 * Q * B * (1 / 2) ^ (k / Q) := by
  have hB0 : 0 ≤ B := by
    have h := hB 0
    rw [Nat.zero_div, pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hstep : ∀ i, ‖t i‖ ≤ ‖t (i + 1)‖ + ‖v i‖ := by
    intro i
    have e : μ * t i = t (i + 1) - v i := by rw [hv]; ring
    calc ‖t i‖ = ‖μ * t i‖ := by rw [norm_mul, hμ, one_mul]
      _ = ‖t (i + 1) - v i‖ := by rw [e]
      _ ≤ ‖t (i + 1)‖ + ‖v i‖ := norm_sub_le _ _
  have hJ : ∀ J, ‖t k‖ ≤ ‖t (k + J)‖ + ∑ j ∈ Finset.range J, ‖v (k + j)‖ := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have h := hstep (k + J)
      rw [show k + (J + 1) = k + J + 1 by omega]
      linarith
  have hsum : ∀ J, ∑ j ∈ Finset.range J, ‖v (k + j)‖ ≤ 2 * Q * B * (1 / 2) ^ (k / Q) := by
    intro J
    calc ∑ j ∈ Finset.range J, ‖v (k + j)‖
        ≤ ∑ j ∈ Finset.range J, B * ((1 / 2 : ℝ) ^ (k / Q) * (1 / 2) ^ (j / Q)) := by
          refine Finset.sum_le_sum fun j _ => (hB (k + j)).trans ?_
          rw [← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.div_add_div_le_add_div (x := k) (y := j) (z := Q))) hB0
      _ = B * (1 / 2 : ℝ) ^ (k / Q) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j / Q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ B * (1 / 2 : ℝ) ^ (k / Q) * (2 * Q) :=
          mul_le_mul_of_nonneg_left (sum_range_half_pow_div_le hQ J) (by positivity)
      _ = 2 * Q * B * (1 / 2) ^ (k / Q) := by ring
  have hlim : Tendsto (fun J => ‖t (k + J)‖ + 2 * Q * B * (1 / 2 : ℝ) ^ (k / Q)) atTop
      (𝓝 (0 + 2 * Q * B * (1 / 2 : ℝ) ^ (k / Q))) := by
    have h1 : Tendsto (fun J => t (k + J)) atTop (𝓝 0) :=
      ht.comp ((tendsto_add_atTop_nat k).congr fun J => add_comm J k)
    have h2 := h1.norm
    rw [norm_zero] at h2
    exact h2.add_const _
  rw [zero_add] at hlim
  exact ge_of_tendsto' hlim fun J => (hJ J).trans (by linarith [hsum J])

variable {W : Type v} [AddCommGroup W] [Module ℂ W]

/-- **Inverting a product of unitary factors.** Let `K` be a `T`-stable subspace on which every
coefficient sequence `ℓ(T^k x)` tends to `0`, and let `s` be a multiset of complex numbers of
norm one. If `‖ℓ(T^k ∏_{μ ∈ s}(T - μ) x)‖ ≤ B (1/2)^{⌊k/Q⌋}` for `x ∈ K`, then
`‖ℓ(T^k x)‖ ≤ (2Q)^{|s|} B (1/2)^{⌊k/Q⌋}`. -/
theorem norm_apply_le_of_aeval_prod_X_sub_C_le (T : Module.End ℂ W) (ℓ : W →ₗ[ℂ] ℂ)
    (K : Submodule ℂ W) (hK : ∀ x ∈ K, T x ∈ K)
    (hdec : ∀ x ∈ K, Tendsto (fun k => ℓ ((T ^ k) x)) atTop (𝓝 0)) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∀ s : Multiset ℂ, (∀ μ ∈ s, ‖μ‖ = 1) → ∀ x ∈ K, ∀ B : ℝ,
      (∀ k, ‖ℓ ((T ^ k) (aeval T (s.map fun μ => X - C μ).prod x))‖ ≤ B * (1 / 2) ^ (k / Q)) →
      ∀ k, ‖ℓ ((T ^ k) x)‖ ≤ (2 * Q) ^ Multiset.card s * B * (1 / 2) ^ (k / Q) := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ x _ B hB k
    simpa using hB k
  | cons μ s ih =>
    intro hs x hx B hB k
    have hμ : ‖μ‖ = 1 := hs μ (Multiset.mem_cons_self μ s)
    have hs' : ∀ ν ∈ s, ‖ν‖ = 1 := fun ν hν => hs ν (Multiset.mem_cons_of_mem hν)
    set x' := T x - μ • x with hx'
    have hx'K : x' ∈ K := K.sub_mem (hK x hx) (K.smul_mem μ hx)
    have happ : aeval T ((μ ::ₘ s).map fun μ => X - C μ).prod x =
        aeval T (s.map fun μ => X - C μ).prod x' := by
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply]
      congr 1
      simp [hx', map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
    have hIH := ih hs' x' hx'K B (fun k => by rw [← happ]; exact hB k)
    have hstep := norm_le_of_forwardDifference_le (t := fun k => ℓ ((T ^ k) x))
      (v := fun k => ℓ ((T ^ k) x')) hμ (fun k => by
        simp only [hx', map_sub, map_smul, pow_succ, Module.End.mul_apply, smul_eq_mul])
      (hdec x hx) hQ hIH k
    rw [Multiset.card_cons, pow_succ]
    calc ‖ℓ ((T ^ k) x)‖ ≤ 2 * Q * ((2 * Q) ^ Multiset.card s * B) * (1 / 2) ^ (k / Q) := hstep
      _ = (2 * Q) ^ Multiset.card s * (2 * Q) * B * (1 / 2) ^ (k / Q) := by ring

end Inverse

section Main

/-- **Uniform decay of the stable part.** Given `D` and `0 ≤ r₀ < 1` there is `Q ≥ 1` with the
following property. Let `T` be an endomorphism, `ℓ` a linear form, and `y = y_w + y_s` with
`∏_{μ ∈ s_w}(T - μ) y_w = 0` for a multiset `s_w` of at most `D` complex numbers of norm one,
and `p_s(T) y_s = 0` for a monic `p_s` of degree at most `D` whose roots have norm at most `r₀`.
If `‖ℓ(T^j y)‖ ≤ M` for `j < Q (D + 1) + D`, then
`‖ℓ(T^n y_s)‖ ≤ (2Q)^D 2^D 2^D M (1/2)^{⌊n/Q⌋}` for every `n`. -/
theorem exists_stablePart_decay (D : ℕ) {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr : r₀ < 1) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W)
      (ℓ : W →ₗ[ℂ] ℂ) (sw : Multiset ℂ) (ps : ℂ[X]), Multiset.card sw ≤ D →
      (∀ μ ∈ sw, ‖μ‖ = 1) → ps.Monic → ps.natDegree ≤ D → (∀ z ∈ ps.roots, ‖z‖ ≤ r₀) →
      ∀ yw ys : W, aeval T (sw.map fun μ => X - C μ).prod yw = 0 → aeval T ps ys = 0 →
      ∀ M : ℝ, (∀ j < Q * (D + 1) + D, ‖ℓ ((T ^ j) (yw + ys))‖ ≤ M) →
      ∀ n, ‖ℓ ((T ^ n) ys)‖ ≤ (2 * Q) ^ D * (2 ^ D * (2 ^ D * M)) * (1 / 2) ^ (n / Q) := by
  obtain ⟨Q, hQ1, hQ⟩ := exists_pow_decay_of_roots_le.{v} D hr0 hr
  refine ⟨Q, hQ1, ?_⟩
  intro W _ _ T ℓ sw ps hsw hswn hpsm hpsd hpsr yw ys hyw hys M hM n
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by positivity))
  -- pad `ps` to degree exactly `D`
  set ps' : ℂ[X] := X ^ (D - ps.natDegree) * ps with hps'
  have hps'm : ps'.Monic := (monic_X_pow _).mul hpsm
  have hps'd : ps'.natDegree = D := by
    rw [hps', (monic_X_pow _).natDegree_mul hpsm, natDegree_X_pow]
    omega
  have hps'r : ∀ z ∈ ps'.roots, ‖z‖ ≤ r₀ := by
    intro z hz
    rw [hps', roots_mul hps'm.ne_zero, roots_X_pow, Multiset.mem_add] at hz
    rcases hz with hz | hz
    · rw [Multiset.mem_nsmul] at hz
      rw [Multiset.mem_singleton.1 hz.2, norm_zero]
      exact hr0
    · exact hpsr z hz
  have hcomm : ∀ (p q : ℂ[X]) (x : W), aeval T p (aeval T q x) = aeval T q (aeval T p x) := by
    intro p q x
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  let K : Submodule ℂ W := LinearMap.ker (aeval T ps')
  have hysK : ys ∈ K := by
    change aeval T ps' ys = 0
    rw [hps', map_mul, Module.End.mul_apply, hys, map_zero]
  have hK : ∀ x ∈ K, T x ∈ K := by
    intro x hx
    change aeval T ps' (T x) = 0
    have h := hcomm ps' X x
    rw [aeval_X] at h
    rw [h]
    change T (aeval T ps' x) = 0
    rw [show aeval T ps' x = 0 from hx, map_zero]
  have hdec : ∀ x ∈ K, Tendsto (fun k => ℓ ((T ^ k) x)) atTop (𝓝 0) := by
    intro x hx
    set Mx : ℝ := ∑ m ∈ Finset.range (Q * (D + 1)), ‖ℓ ((T ^ m) x)‖
    have hb := hQ T ℓ x ps' hps'm hps'd hps'r hx Mx fun m hm =>
      Finset.single_le_sum (f := fun m => ‖ℓ ((T ^ m) x)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 hm)
    have hlim : Tendsto (fun k : ℕ => 2 ^ D * Mx * (1 / 2 : ℝ) ^ (k / Q)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k / Q)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Nat.tendsto_div_const_atTop (by omega))
      simpa using h1.const_mul (2 ^ D * Mx)
    exact squeeze_zero_norm hb hlim
  -- the sequence `u = ℓ(T^k p_w(T) y_s)` decays
  set pw : ℂ[X] := (sw.map fun μ => X - C μ).prod with hpw
  set x' := aeval T pw ys with hx'
  have hx'K : x' ∈ K := by
    change aeval T ps' (aeval T pw ys) = 0
    rw [hcomm]
    rw [show aeval T ps' ys = 0 from hysK, map_zero]
  have hx'y : x' = aeval T pw (yw + ys) := by rw [map_add, hyw, zero_add]
  have hwin : ∀ m < Q * (D + 1), ‖ℓ ((T ^ m) x')‖ ≤ 2 ^ D * M := by
    intro m hm
    rw [hx'y]
    refine (norm_apply_aeval_prod_X_sub_C_le T ℓ (yw + ys) sw (fun μ hμ => (hswn μ hμ).le) m M
      fun j hj => hM (m + j) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsw) hM0
  have hu := hQ T ℓ x' ps' hps'm hps'd hps'r hx'K (2 ^ D * M) hwin
  have hfin := norm_apply_le_of_aeval_prod_X_sub_C_le T ℓ K hK hdec hQ1 sw hswn ys hysK
    (2 ^ D * (2 ^ D * M)) (fun k => by
      have h := hu k
      rw [← hx']
      linarith) n
  refine hfin.trans ?_
  have hQ0 : (1 : ℝ) ≤ 2 * Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    linarith
  gcongr

end Main

end Langlands.HarishChandraSchwartz
