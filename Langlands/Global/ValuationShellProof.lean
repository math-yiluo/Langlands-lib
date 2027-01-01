import Langlands.Global.ValuationShell
import Langlands.Global.EulerIdealProfileProof

/-! # Inclusion-exclusion on products of valuation shells -/

noncomputable section

open scoped Classical

namespace Langlands.Global.IdealCount

universe u

variable {W : Type u} [Fintype W]

private theorem shell_total (q : W → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1 / 2) :
    HasSum (shellMass q) 1 := by
  have h (i : W) : HasSum (fun n : ℕ => q i ^ n * (1 - q i)) 1 := by
    have hi : q i < 1 := lt_of_le_of_lt (hq' i) (by norm_num)
    simpa only [inv_mul_cancel₀ (sub_pos.mpr hi).ne'] using
      (hasSum_geometric_of_lt_one (hq i) hi).mul_right (1 - q i)
  unfold shellMass
  simpa only [fun i => (h i).tsum_eq, Finset.prod_const_one] using
    hasSum_pi_mul (fun i (n : ℕ) => q i ^ n * (1 - q i)) (fun i => (h i).summable)

private theorem expand_signed (b : W → ℕ) (f : W → ℕ → ℝ) :
    (∑ s : W → Bool, (∏ i, if s i then (-1 : ℝ) else 1) *
      ∏ i, f i (b i + (s i).toNat)) = ∏ i, (f i (b i) - f i (b i + 1)) := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (t : Bool) => (if t then (-1 : ℝ) else 1) *
    f i (b i + t.toNat))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [sub_eq_add_neg, add_comm]

private theorem shell_abs (q : W → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1 / 2)
    (b : W → ℕ) (c : ℝ) :
    (∑ s : W → Bool, ‖c * (∏ i, if s i then (-1 : ℝ) else 1) *
        powerMass q (fun i => b i + (s i).toNat)‖) ≤ 3 ^ Fintype.card W * ‖c * shellMass q b‖ := by
  have hs (s : W → Bool) : ‖∏ i, if s i then (-1 : ℝ) else 1‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by split <;> simp
  have hp (a : W → ℕ) : ‖powerMass q a‖ = powerMass q a :=
    Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hq i) _)
  have hm : 0 ≤ shellMass q b := Finset.prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (hq i) _) (sub_nonneg.mpr ((hq' i).trans (by norm_num)))
  simp only [norm_mul, hs, mul_one, hp, Real.norm_of_nonneg hm, ← Finset.mul_sum]
  rw [mul_left_comm (3 ^ Fintype.card W : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold powerMass shellMass
  rw [← Fintype.prod_sum (fun i (t : Bool) => q i ^ (b i + t.toNat)),
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => pow_nonneg (hq i) _) ?_
  intro i _
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, add_zero, pow_succ]
  have h : q i + 1 ≤ 3 * (1 - q i) := by linarith [hq' i]
  convert mul_le_mul_of_nonneg_left h (pow_nonneg (hq i) (b i)) using 1 <;> ring

private theorem shell_value (b y : W → ℕ) (c : ℝ) :
    (∑ s : W → Bool, if (fun i => b i + (s i).toNat) ≤ y then
      c * (∏ i, if s i then (-1 : ℝ) else 1) else 0) = if b = y then c else 0 := by
  let f : W → ℕ → ℝ := fun i n => if n ≤ y i then 1 else 0
  have hf (i : W) : f i (b i) - f i (b i + 1) = if b i = y i then 1 else 0 := by
    unfold f
    split_ifs <;> first | omega | norm_num
  have he := congrArg (c * ·) (expand_signed b f)
  simp only [hf, Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff, mul_ite,
    mul_one, mul_zero, Finset.mul_sum] at he
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) he
  simp only [f, Fintype.prod_ite_zero, Finset.prod_const_one, mul_ite, mul_one, mul_zero,
    Pi.le_def]

/-- An exact shell is the alternating sum of the boxes obtained by
increasing each exponent by zero or one. -/
theorem valuationShell : ValuationShellStatement.{u} := by
  intro W _ q hq hq'
  have ht := shell_total q hq hq'
  refine ⟨ht, ?_⟩
  intro H m hH
  let A := (W → ℕ) × (W → Bool)
  let e : A → W → ℕ := fun a i => a.1 i + (a.2 i).toNat
  let d : A → ℝ := fun a => (H a.1 - 1) * ∏ i, if a.2 i then (-1 : ℝ) else 1
  let F : A → ℝ := fun a => d a * powerMass q (e a)
  have hΔ : HasSum (fun b => (H b - 1) * shellMass q b) (m - 1) :=
    (hH.sub ht).congr_fun fun b => by simp [sub_mul]
  have bound (b : W → ℕ) : (∑' s, ‖F (b, s)‖) ≤ 3 ^ Fintype.card W * ‖(H b - 1) * shellMass q b‖ := by
    rw [tsum_fintype]
    exact shell_abs q hq hq' b (H b - 1)
  have hB := hΔ.summable.norm.mul_left (3 ^ Fintype.card W)
  have hS := hB.of_nonneg_of_le (fun b => tsum_nonneg fun s => norm_nonneg (F (b,s))) bound
  have hF : Summable fun a => ‖F a‖ :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun _ => (hasSum_fintype _).summable, hS⟩
  refine ⟨A, e, d, hF.of_norm.hasSum_iff.mpr ?_, ?_, ?_⟩
  · rw [hF.of_norm.tsum_prod, ← hΔ.tsum_eq]
    apply tsum_congr
    intro b
    rw [tsum_fintype]
    simp only [F, d, e, powerMass, mul_assoc, ← Finset.mul_sum]
    rw [expand_signed b (fun i n => q i ^ n)]
    simp only [shellMass, pow_succ, mul_sub, mul_one]
  · change (∑' a, ‖F a‖) ≤ _
    rw [hF.tsum_prod, ← tsum_mul_left]
    exact hS.tsum_le_tsum bound hB
  · intro y
    have hs : Summable (fun a => if e a ≤ y then d a else 0) := by
      refine summable_of_ne_finset_zero
        (s := Fintype.piFinset (fun i => Finset.Iic (y i)) ×ˢ Finset.univ) fun a ha => ?_
      split_ifs with h
      · exact (ha (Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr
          (fun i => Finset.mem_Iic.mpr (le_trans (Nat.le_add_right _ _) (h i))),
          Finset.mem_univ _⟩)).elim
      · rfl
    rw [hs.hasSum_iff, hs.tsum_prod, ← tsum_ite_eq y (fun b => H b - 1)]
    refine tsum_congr fun b => ?_
    rw [tsum_fintype]
    exact shell_value b y (H b - 1)

end Langlands.Global.IdealCount
