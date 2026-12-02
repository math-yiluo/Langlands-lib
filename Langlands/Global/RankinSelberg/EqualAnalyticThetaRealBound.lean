import Langlands.Global.RankinSelberg.EqualAnalyticThetaBound

/-! # The adelic theta estimate with a real decay exponent -/

noncomputable section

universe u

open NumberField MeasureTheory
open scoped Classical ENNReal

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal.EqualAnalytic

/-- In the bound for the nonzero rational theta series, the decay exponent can
be any real number strictly greater than the rational lattice dimension. -/
def ThetaNormRealBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ)
    {Ψ : RowVector F n → ℂ}, IsRowDominated F n Ψ →
    ∀ {Q : Set (AdelicGL F n)}, IsCompact Q →
      ∀ r : ℝ, ((n * Module.finrank ℚ F : ℕ) : ℝ) < r →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Fin n → ℝ) (t : ℝ), (∀ j, t ≤ x j) →
          ∀ q ∈ Q, thetaNorm F n Ψ (AdelicGL.ofInfinite F n (torInf F n x) * q) ≤
            ENNReal.ofReal (K * Real.exp (-(r * t)))

private theorem le_rpow_interpolation {a b c p : ℝ} (ha : 0 ≤ a)
    (hb : a ≤ b) (hc : a ≤ c) (hp : 0 < p) (hp₁ : p ≤ 1) :
    a ≤ c ^ (1 - p) * b ^ p := by
  obtain rfl | ha₀ := ha.eq_or_lt
  · positivity
  calc a = a ^ (1 - p) * a ^ p := by
        rw [← Real.rpow_add ha₀, sub_add_cancel, Real.rpow_one]
    _ ≤ c ^ (1 - p) * b ^ p :=
      mul_le_mul (Real.rpow_le_rpow ha₀.le hc (sub_nonneg.mpr hp₁))
        (Real.rpow_le_rpow ha₀.le hb hp.le) (Real.rpow_nonneg ha₀.le _)
        (Real.rpow_nonneg (ha₀.le.trans hc) _)

theorem thetaNormRealBound : ThetaNormRealBoundStatement.{u} := by
  intro F _ _ n Ψ hΨ Q hQ r hr
  have hr₀ : 0 < r := (Nat.cast_nonneg _).trans_lt hr
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hN₀ : 0 < (N : ℝ) := hr₀.trans_le hN
  let p : ℝ := r / N
  have hp : 0 < p := div_pos hr₀ hN₀
  have hp₁ : p ≤ 1 := (div_le_iff₀ hN₀).mpr (by simpa using hN)
  have hNp : (N : ℝ) * p = r := by
    dsimp [p]
    field_simp
  obtain ⟨d, hd, K₁, hsupp, hdec⟩ := exists_uniform_dominated F n hΨ hQ N
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_rowEmbedding F n d hd
  obtain ⟨_, _, _, hdec₀⟩ := hΨ
  obtain ⟨K₀, hK₀⟩ := hdec₀ 0
  let B : ℝ := |K₁| * (1 / δ + 1) ^ N
  let L : ℝ := (max K₀ 1) ^ (1 - p) * B ^ p
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let w : RatRow F n → ℝ := fun C =>
    (IntegralRows F n d).indicator (fun ξ => (1 + ‖rowEmbedding F n ξ‖) ^ (-r))
      (ratRowVec F n C)
  have hw : Summable w := (summable_subtype_iff_indicator.mp
    (summable_integralRows F n d hd hr)).comp_injective (ratRowVec_injective F n)
  have hw₀ (C : RatRow F n) : 0 ≤ w C := Set.indicator_nonneg (fun _ _ => by positivity) _
  have hwpow (C : RatRow F n) : latticeWeight F n d N C ^ p = w C := by
    by_cases hmem : ratRowVec F n C ∈ IntegralRows F n d
    · simp only [latticeWeight, w, Set.indicator_of_mem hmem]
      rw [← Real.rpow_mul (by positivity), neg_mul, hNp]
    · simp only [latticeWeight, w, Set.indicator_of_notMem hmem, Real.zero_rpow hp.ne']
  refine ⟨L * ∑' C, w C, mul_nonneg hL (tsum_nonneg hw₀), fun x t ht q hq => ?_⟩
  have hpoint (C : RatRow F n) (hC : C ≠ 0) :
      ‖Ψ (ratRow F n C * (AdelicGL.ofInfinite F n (torInf F n x) * q).val)‖ ≤
        L * Real.exp (-(r * t)) * w C := by
    let a := ‖Ψ (ratRow F n C * (AdelicGL.ofInfinite F n (torInf F n x) * q).val)‖
    have ha₀ : 0 ≤ a := norm_nonneg _
    have ha₁ : a ≤ max K₀ 1 := le_trans (by simpa [a] using hK₀ _) (le_max_left _ _)
    have ha₂ : a ≤ B * Real.exp (-(N * t)) * latticeWeight F n d N C :=
      norm_rowMul_torInf_le F n hsupp hdec hδ hδle x t ht q hq C hC
    have hexp : (Real.exp (-(N * t))) ^ p = Real.exp (-(r * t)) := by
      rw [← Real.exp_mul]
      congr 1
      calc -(N * t) * p = -((N : ℝ) * p) * t := by ring
        _ = _ := by rw [hNp]; ring
    change a ≤ _
    calc a ≤ (max K₀ 1) ^ (1 - p) *
          (B * Real.exp (-(N * t)) * latticeWeight F n d N C) ^ p :=
        le_rpow_interpolation ha₀ ha₂ ha₁ hp hp₁
      _ = L * Real.exp (-(r * t)) * w C := by
        dsimp only [L]
        rw [Real.mul_rpow (by positivity) (latticeWeight_nonneg F n d N C),
          Real.mul_rpow hB (by positivity), hwpow, hexp]
        ring
  calc
    thetaNorm F n Ψ (AdelicGL.ofInfinite F n (torInf F n x) * q)
        ≤ ∑' C, ENNReal.ofReal (L * Real.exp (-(r * t)) * w C) := by
      refine ENNReal.tsum_le_tsum fun C => ?_
      split_ifs with hC
      · exact zero_le
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hpoint C hC)
    _ = ENNReal.ofReal ((L * ∑' C, w C) * Real.exp (-(r * t))) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun C => mul_nonneg (by positivity : 0 ≤ L * Real.exp (-(r * t))) (hw₀ C))
        (hw.mul_left _), tsum_mul_left]
      ring_nf

end Langlands.Global.RankinSelbergGlobal.EqualAnalytic
