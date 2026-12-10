import Langlands.Analysis.PolynomialExponentialLimitOneDim

/-! # A distinguished coordinate in an exponential-polynomial expansion -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

open PolyExpLimit (mono card_filter_lt_of_lt)

/-- A finite sum of products of coordinate monomial exponentials is continuous. -/
theorem continuous_coordinateExponentialPolynomial {m : ℕ} (N : Fin m → ℕ)
    (r : Fin m → ℕ → ℂ) (b : (∀ i, Fin (N i)) → ℂ) :
    Continuous (fun x : Fin m → ℝ => ∑ j, b j * ∏ i, mono (r i) (j i) (x i)) := by
  classical
  refine continuous_finsetSum _ fun j _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => ?_)
  unfold mono
  have hcast : Continuous (fun x : Fin m → ℝ => (x i : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply i)
  exact (hcast.pow _).mul (Complex.continuous_exp.comp (continuous_const.mul hcast))

/-- The first coordinate has a one-variable expansion with continuous coefficients in the other
coordinates and distinct exponent and degree pairs. -/
def HeadCoordinateExpansionStatement : Prop :=
  ∀ {m : ℕ} (N : Fin (m + 1) → ℕ) (r : Fin (m + 1) → ℕ → ℂ)
    (b : (∀ i, Fin (N i)) → ℂ),
    ∃ (z : Fin (N 0) → ℂ) (d : Fin (N 0) → ℕ) (c : Fin (N 0) → (Fin m → ℝ) → ℂ),
      Function.Injective (fun i => (z i, d i)) ∧ (∀ i, Continuous (c i)) ∧
      ∀ (t : ℝ) (x : Fin m → ℝ),
        (∑ j, b j * ∏ i, mono (r i) (j i) ((Fin.cons t x : Fin (m + 1) → ℝ) i)) =
          ∑ i, c i x * (t : ℂ) ^ d i * Complex.exp (z i * (t : ℂ))

theorem headCoordinateExpansion : HeadCoordinateExpansionStatement := by
  classical
  intro m N r b
  let d (u : Fin (N 0)) := ((Finset.range u.val).filter fun j => r 0 j = r 0 u.val).card
  let c (u : Fin (N 0)) (x : Fin m → ℝ) :=
    ∑ v : (∀ i : Fin m, Fin (N i.succ)),
      b (Fin.cons u v) * ∏ i, mono (r i.succ) (v i) (x i)
  refine ⟨fun u => r 0 u, d, c, ?_, ?_, ?_⟩
  · intro u v huv
    have hz : r 0 u = r 0 v := congrArg Prod.fst huv
    have hd : d u = d v := congrArg Prod.snd huv
    rcases lt_trichotomy u v with h | h | h
    · exact (ne_of_lt (card_filter_lt_of_lt (r 0) h hz) hd).elim
    · exact h
    · exact (ne_of_lt (card_filter_lt_of_lt (r 0) h hz.symm) hd.symm).elim
  · intro u
    exact continuous_coordinateExponentialPolynomial (fun i => N i.succ) (fun i => r i.succ)
      (fun v => b (Fin.cons u v))
  · intro t x
    let f (w : Fin (N 0) × (∀ i : Fin m, Fin (N i.succ))) :=
      b (Fin.cons w.1 w.2) * (mono (r 0) w.1 t *
        ∏ i : Fin m, mono (r i.succ) (w.2 i) (x i))
    calc
      _ = ∑ w, f w := by
        symm
        exact Fintype.sum_equiv (Fin.consEquiv (fun i => Fin (N i))) f _ (fun j => by
          simp [f, Fin.prod_univ_succ, Fin.consEquiv])
      _ = ∑ u, c u x * mono (r 0) u t := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [c, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by dsimp [f]; ring
      _ = _ := Finset.sum_congr rfl fun u _ => by simp only [mono, d, mul_assoc]

/-- A finite exponential polynomial with no active positive real exponents on `U` has a
polynomial bound for nonnegative time and phases in `U ∩ K`, with `K` compact. -/
theorem exponentialPolynomial_bound_of_nonpositive {V ι : Type*}
    [TopologicalSpace V] [Fintype ι] {U K : Set V} (hK : IsCompact K)
    (z : ι → ℂ) (d : ι → ℕ) (c : ι → V → ℂ) (hc : ∀ i, Continuous (c i))
    (hzero : ∀ i x, x ∈ U → 0 < (z i).re → c i x = 0) :
    ∃ (M : ℝ) (n : ℕ), 0 ≤ M ∧ ∀ (t : ℝ) (x : V), 0 ≤ t → x ∈ U → x ∈ K →
      ‖∑ i, c i x * (t : ℂ) ^ d i * Complex.exp (z i * (t : ℂ))‖ ≤ M * (1 + t) ^ n := by
  classical
  let n := ∑ i, d i
  let A (x : V) := ∑ i, ‖c i x‖
  have hA : Continuous A := continuous_finsetSum _ fun i _ => (hc i).norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨max M 0, n, le_max_right _ _, fun t x ht hx hxK => ?_⟩
  have hbase : 1 ≤ 1 + t := le_add_of_nonneg_right ht
  have hAx : |A x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hxK
  have hA_le : A x ≤ max M 0 := (le_abs_self (A x)).trans (hAx.trans (le_max_left M 0))
  calc
    _ ≤ ∑ i, ‖c i x * (t : ℂ) ^ d i * Complex.exp (z i * (t : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c i x‖ * (1 + t) ^ n := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hz : 0 < (z i).re
      · simp [hzero i x hx hz]
      have hi : d i ≤ n := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hp : t ^ d i ≤ (1 + t) ^ n :=
        (pow_le_pow_left₀ ht (by linarith : t ≤ 1 + t) _).trans (pow_le_pow_right₀ hbase hi)
      have he : ‖Complex.exp (z i * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hz) ht
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]
      calc
        _ ≤ ‖c i x‖ * t ^ d i * 1 :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg _) (pow_nonneg ht _))
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = A x * (1 + t) ^ n := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hA_le (pow_nonneg (zero_le_one.trans hbase) _)

end Langlands.Analysis
