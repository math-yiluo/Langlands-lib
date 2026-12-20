import Langlands.Endoscopy.CoTempered.JacquetZeta
import Langlands.Endoscopy.CoTempered.RawZeta
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.Ring

/-! # Telescoping the two outer intervals and evaluating the ratio -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
universe w

variable {q : ℝ}

/-- Each Euler factor is nonzero on a sufficiently small punctured neighborhood of zero. -/
theorem jacquetEuler_ne (hq : 1 < q) (z : ℂ) (a b : ℤ) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, jacquetEuler q z a b s ≠ 0 := by
  let R := (Real.sqrt q : ℂ)
  let c := z * (R ^ (-b) / R ^ a)
  have hl : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  have ht := ((hasDerivAt_id' (0 : ℂ)).neg.mul_const (Real.log q : ℂ)).cexp
  have h := (ht.tendsto_nhdsNE (by simp [hl])).mono_right (nhdsNE_le_cofinite _)
  filter_upwards [h.eventually (le_cofinite_iff_eventually_ne.mp le_rfl c⁻¹)] with s hs
  unfold jacquetEuler
  dsimp only
  rw [mul_right_comm z]
  change 1 - c * Complex.exp (-s * Real.log q) ≠ 0
  exact sub_ne_zero.mpr fun he => hs (inv_eq_of_mul_eq_one_right he.symm).symm

/-- Consecutive ratios cancel down to the two endpoints, even for an empty interval. -/
theorem jacquetInterval_eq (hq : 1 < q) (z : ℂ) (a b : ℤ) (k : ℕ) :
    jacquetInterval q z a b k =ᶠ[𝓝[≠] 0] fun s =>
      jacquetEuler q z a b s / jacquetEuler q z a (b + 2 * (k : ℤ)) s := by
  induction k with
  | zero =>
    filter_upwards [jacquetEuler_ne hq z a b] with s hs
    simp [jacquetInterval, hs]
  | succ k ih =>
    filter_upwards [ih, jacquetEuler_ne hq z a (b + 2 * (k : ℤ))] with s he hn
    unfold jacquetInterval at he ⊢
    rw [Finset.prod_range_succ, he, div_mul_div_cancel₀ hn]
    push_cast
    ring_nf

/-- Both end factors in the unreflected zeta term have the same GL weight. -/
theorem rawZetaTerm_euler (q : ℝ) (z : ℂ) (a : ℤ) {d : ℕ} (hd : 0 < d) (s : ℂ) :
    rawZetaTerm q z a d s =
      (-(Real.sqrt q : ℂ) ^ a / (Real.sqrt q * z * Complex.exp (-s * Real.log q))) ^ (d - 1) *
      jacquetEuler q z a (1 - (d : ℤ)) s / jacquetEuler q z a ((d : ℤ) - 1) s := by
  let R := (Real.sqrt q : ℂ)
  have hpow : R ^ ((d : ℤ) - 1) = R ^ (d - 1) := by
    rw [← Int.natCast_one, ← Int.natCast_sub hd, zpow_natCast]
  unfold rawZetaTerm jacquetEuler
  dsimp only
  rw [neg_sub, zpow_neg, hpow]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, R]

/-- At each weight, the intervals give the quotient before GL reflection. -/
theorem jacquetTerm_eq (hq : 1 < q) {z : ℂ} (hz : z ≠ 0) (a : ℤ) {d t : ℕ}
    (hd : 2 ≤ d) (hdt : d ≤ t) (hp : d % 2 = t % 2) :
    jacquetTerm q z a d t =ᶠ[𝓝[≠] 0] fun s => rawZetaTerm q z a t s / rawZetaTerm q z a d s := by
  let k := (t - d) / 2
  have hl : 1 - (t : ℤ) + 2 * (k : ℤ) = 1 - (d : ℤ) := by omega
  have hu : (d : ℤ) - 1 + 2 * (k : ℤ) = (t : ℤ) - 1 := by omega
  filter_upwards [jacquetInterval_eq hq z a (1 - (t : ℤ)) k,
    jacquetInterval_eq hq z a ((d : ℤ) - 1) k] with s h₁ h₂
  rw [hl] at h₁
  rw [hu] at h₂
  have hr : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (zero_lt_one.trans hq)).ne'
  have hn := div_ne_zero (neg_ne_zero.mpr (zpow_ne_zero a hr))
    (mul_ne_zero (mul_ne_zero hr hz) (Complex.exp_ne_zero (-s * Real.log q)))
  unfold jacquetTerm
  dsimp only
  rw [h₁, h₂, rawZetaTerm_euler q z a (show 0 < t by omega),
    rawZetaTerm_euler q z a (show 0 < d by omega),
    show t - d = (t - 1) - (d - 1) by omega, pow_sub₀ _ hn (by omega)]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem quotient_map (hq : 1 < q) {X : Multiset ℂ} (hx : ∀ z ∈ X, ‖z‖ = 1)
    (a : ℤ) {d t : ℕ} (hd : 2 ≤ d) (hdt : d ≤ t) (hp : d % 2 = t % 2) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, (X.map fun z => jacquetTerm q z a d t s).prod =
      (X.map fun z => rawZetaTerm q z a t s).prod / (X.map fun z => rawZetaTerm q z a d s).prod := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons z X ih =>
    have hz : z ≠ 0 := by
      have he := hx z (Multiset.mem_cons_self _ _)
      intro h
      simp [h] at he
    filter_upwards [ih (fun y hy => hx y (Multiset.mem_cons_of_mem hy)),
      jacquetTerm_eq hq hz a hd hdt hp] with s hs he
    simp only [Multiset.map_cons, Multiset.prod_cons, hs, he, div_mul_div_comm]

/-- After multiplication over all weights, reflection gives the ratio of zeta blocks. -/
theorem jacquetProduct_eq (hq : 1 < q) {X : Multiset ℂ} (hx : ∀ z ∈ X, ‖z‖ = 1)
    (n : ℕ) {d t : ℕ} (hd : 2 ≤ d) (hdt : d ≤ t) (hp : d % 2 = t % 2) :
    jacquetProduct q X n d t =ᶠ[𝓝[≠] 0] fun s => zetaBlock q X n t s / zetaBlock q X n d s := by
  have h : ∀ᶠ s : ℂ in 𝓝[≠] 0, ∀ i ∈ Finset.range n,
      (X.map fun z => jacquetTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) d t s).prod =
      (X.map fun z => rawZetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) t s).prod /
        (X.map fun z => rawZetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) d s).prod :=
    (eventually_all_finset _).mpr fun _ _ => quotient_map hq hx _ hd hdt hp
  filter_upwards [h] with s hs
  unfold jacquetProduct
  rw [Finset.prod_congr rfl hs]
  -- Reflect only the two products of positive endpoints.
  simp only [rawZetaTerm, zetaBlock, zetaTerm, Multiset.prod_map_div, Finset.prod_div_distrib]
  congr 1 <;> congr 1
  all_goals
    rw [← Finset.prod_range_reflect]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have ha : 2 * (↑(n - 1 - i) : ℤ) + 1 - (n : ℤ) = -(2 * (i : ℤ) + 1 - (n : ℤ)) := by omega
    simp only [ha, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]

private theorem block_quotient {W : Type w} [DecidableEq W] (b ρ : W) (n d t : ℕ)
    (hdt : d ≤ t) (hp : d % 2 = t % 2) {m : ℕ} (hm : m = if b = ρ then 1 else 0) :
    blockSign n t ^ m / blockSign n d ^ m = jacquetSign b ρ n d t := by
  rw [hm]
  by_cases h : b = ρ
  · simp only [h, ite_true, pow_one, blockSign, jacquetSign, true_and, Nat.even_iff]
    split_ifs <;> norm_num <;> omega
  · simp [h, jacquetSign]

/-- The two outer intervals of AGIKMS §7.4 and their value via the §7.3 block calculation. -/
theorem jacquetZeta : JacquetZetaStatement.{w} := by
  intro hi W _ q X b ρ n d t hq hx hinv hm hn hd hdt hp
  refine ⟨jacquetProduct_eq hq hx n hd hdt hp, ?_⟩
  obtain ⟨f, hf, hf0, ef⟩ := hi.2 q X n t hq hx hinv hn (by omega)
  obtain ⟨g, hg, hg0, eg⟩ := hi.2 q X n d hq hx hinv hn (by omega)
  have hne : g 0 ≠ 0 := by
    rw [hg0]
    apply pow_ne_zero
    unfold blockSign
    split_ifs <;> simp
  refine ⟨fun s => f s / g s, hf.div hg hne, ?_, ef.div eg⟩
  simp only [hf0, hg0]
  exact block_quotient b ρ n d t hdt hp hm

end Langlands.Endoscopy.CoTempered
