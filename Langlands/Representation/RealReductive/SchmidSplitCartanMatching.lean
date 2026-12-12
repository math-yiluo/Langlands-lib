import Langlands.Representation.RealReductive.SchmidSplitCartanNumerator
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # The finite exponential calculation in the split-Cartan matching formula -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped BigOperators Topology
open Classical

namespace Langlands.RealReductive

variable {W X : Type*} [Fintype W]

/-- The expansion of a Weyl numerator in the compact variable `x` and the real
split ray parameter `t`. The indices here can range over the complex Weyl group. -/
def schmidSplitCartanExpansion (rate : W → ℝ) (wall : W → X → ℂ) (coeff : W → ℂ)
    (x : X) (t : ℝ) : ℂ :=
  ∑ w, coeff w * Complex.exp (wall w x + (rate w * t : ℝ))

/-- A polynomial bound on the split ray eliminates every strictly growing
exponential when the tangential exponentials separate indices at equal rates. -/
theorem schmidSplitCartanExpansion_coeff_eq_zero_of_growth
    (rate : W → ℝ) (wall : W → X → ℂ) (coeff : W → ℂ)
    (hsep : ∀ a : ℝ, LinearIndependent ℂ
      (fun w : {w : W // rate w = a} => fun x => Complex.exp (wall w x)))
    (hgrowth : ∀ x, ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖schmidSplitCartanExpansion rate wall coeff x t‖ ≤ C * t ^ n)
    (w : W) (hw : 0 < rate w) : coeff w = 0 := by
  by_contra hw₀
  let support := Finset.univ.filter fun k => coeff k ≠ 0
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_max_image support rate ⟨w, by simp [support, hw₀]⟩
  have hpos : 0 < rate j := hw.trans_le (hmax w (by simp [support, hw₀]))
  let scaled (x : X) (t : ℝ) :=
    ∑ k, coeff k * Complex.exp (wall k x + ((rate k - rate j) * t : ℝ))
  have hscale (x : X) (t : ℝ) : scaled x t =
      (Real.exp (-rate j * t) : ℂ) * schmidSplitCartanExpansion rate wall coeff x t := by
    unfold scaled schmidSplitCartanExpansion
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hzero (x : X) : Tendsto (scaled x) atTop (𝓝 0) := by
    obtain ⟨C, n, hbound⟩ := hgrowth x
    have hlim : Tendsto (fun t : ℝ => Real.exp (-rate j * t) * (C * t ^ n)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast, mul_zero, mul_left_comm, mul_comm, mul_assoc] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (rate j) hpos).const_mul C
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hbound] with t ht
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
  have hlimit (x : X) :
      Tendsto (scaled x) atTop
        (𝓝 (∑ k, if rate k = rate j then coeff k * Complex.exp (wall k x) else 0)) := by
    unfold scaled
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hkj : rate k = rate j
    · simp [hkj]
    simp only [hkj, ite_false]
    by_cases hk₀ : coeff k = 0
    · simp [hk₀]
    have hlt : rate k < rate j := lt_of_le_of_ne (hmax k (by simp [support, hk₀])) hkj
    have hdecay : Tendsto (fun t : ℝ => Real.exp ((rate k - rate j) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hlt)).2 tendsto_id)
    have hcomplex : Tendsto (fun t : ℝ => (Real.exp ((rate k - rate j) * t) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hdecay
    simpa only [Complex.exp_add, Complex.ofReal_exp, ← mul_assoc, mul_zero] using
      hcomplex.const_mul (coeff k * Complex.exp (wall k x))
  have hwall : (∑ k : {k : W // rate k = rate j},
      coeff k • (fun x => Complex.exp (wall k x))) = 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => rate k = rate j)
      (by simp) (fun k => coeff k * Complex.exp (wall k x)), Finset.sum_filter]
    exact tendsto_nhds_unique (hlimit x) (hzero x)
  exact (Finset.mem_filter.mp hj).2
    (Fintype.linearIndependent_iff.mp (hsep (rate j)) _ hwall ⟨j, rfl⟩)

/-- The signed matching and the growth bound determine Schmid's split-Cartan
numerator. The split rate is measured in the direction of the negative chamber. -/
theorem schmidSplitCartanExpansion_eq_numerator
    {E : Type*} (weyl : Finset W) (positive : Finset E) (root : W → E) (sign : W → ℂ)
    (s : Equiv.Perm W) (hs : Function.Involutive s)
    (rate : W → ℝ) (wall : W → X → ℂ) (coeff : W → ℂ)
    (hsrate : ∀ w, rate (s w) = -rate w) (hregular : ∀ w, rate w ≠ 0)
    (hside : ∀ w ∈ weyl, root w ∈ positive ↔ rate w < 0)
    (hsep : ∀ a : ℝ, LinearIndependent ℂ
      (fun w : {w : W // rate w = a} => fun x => Complex.exp (wall w x)))
    (hmatch : ∀ w, coeff w - coeff (s w) =
      (if w ∈ weyl then sign w else 0) - (if s w ∈ weyl then sign (s w) else 0))
    (hgrowth : ∀ x, ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖schmidSplitCartanExpansion rate wall coeff x t‖ ≤ C * t ^ n)
    (x : X) (t : ℝ) :
    schmidSplitCartanExpansion rate wall coeff x t =
      schmidSplitCartanNumerator weyl positive root sign
        (fun w => wall w x + (rate w * t : ℝ))
        (fun w => wall (s w) x + (rate (s w) * t : ℝ)) := by
  let b (w : W) := if w ∈ weyl then sign w else 0
  let mode (w : W) := Complex.exp (wall w x + (rate w * t : ℝ))
  have hvanish (w : W) (hw : 0 < rate w) : coeff w = 0 :=
    schmidSplitCartanExpansion_coeff_eq_zero_of_growth rate wall coeff hsep hgrowth w hw
  have hcoeff (w : W) : coeff w = if rate w < 0 then b w - b (s w) else 0 := by
    rcases (hregular w).lt_or_gt with hw | hw
    · have hsw : 0 < rate (s w) := by rwa [hsrate, neg_pos]
      simpa only [hw, ite_true, hvanish (s w) hsw, sub_zero, b] using hmatch w
    · simp only [not_lt_of_gt hw, ite_false, hvanish w hw]
  have hreindex :
      (∑ w, if rate w < 0 then b (s w) * mode w else 0) =
        ∑ w, if rate w < 0 then 0 else b w * mode (s w) := by
    rw [← Equiv.sum_comp s (fun w => if rate w < 0 then 0 else b w * mode (s w))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases (hregular w).lt_or_gt with hw | hw
    · have hsw : ¬rate (s w) < 0 := by rw [hsrate]; exact not_lt_of_ge (neg_nonneg.mpr hw.le)
      simp only [hw, hsw, ite_true, ite_false, hs w]
    · have hsw : rate (s w) < 0 := by rwa [hsrate, neg_lt_zero]
      simp only [not_lt_of_gt hw, hsw, ite_true, ite_false]
  calc
    schmidSplitCartanExpansion rate wall coeff x t =
        (∑ w, if rate w < 0 then b w * mode w else 0) -
        (∑ w, if rate w < 0 then b (s w) * mode w else 0) := by
      rw [← Finset.sum_sub_distrib]
      change ∑ w, coeff w * mode w = _
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hcoeff]
      split_ifs <;> simp only [sub_mul, zero_mul, sub_zero]
    _ = ∑ w, b w * (if rate w < 0 then mode w else -mode (s w)) := by
      rw [hreindex, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> simp only [sub_zero, zero_sub, mul_neg]
    _ = schmidSplitCartanNumerator weyl positive root sign _ _ := by
      unfold schmidSplitCartanNumerator
      refine (Finset.sum_subset (Finset.subset_univ weyl) (fun w _ hw => ?_)).symm.trans ?_
      · simp only [b, hw, ite_false, zero_mul]
      · refine Finset.sum_congr rfl fun w hw => ?_
        simp only [b, hw, ite_true, hside w hw, mode]

end Langlands.RealReductive
