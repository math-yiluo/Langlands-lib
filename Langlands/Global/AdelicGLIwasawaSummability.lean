import Langlands.Global.AdelicGLBorelBandCounting
import Langlands.Covering.GenuineEisensteinSeries
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summability of the spherical Iwasawa weight on rational Borel cosets -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open GeneralLinear NumberField Set
open Langlands.Covering.GenuineAutomorphic (RationalParabolicCosets)
open RankinSelbergGlobal.AdelicDiagonalUnipotentModulus
  (diagonalModulus diagonalModulus_eq_prod_Ioi)
open scoped NNReal ENNReal

universe u

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

local notation:max "valℝ" x:arg => (((x : ℝ≥0ˣ) : ℝ≥0) : ℝ)

private theorem valℝ_pos (x : ℝ≥0ˣ) : 0 < valℝ x :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr x.ne_zero)

/-- The diagonal norm weight in logarithmic coordinates. -/
theorem iwasawaWeight_eq_exp_sum (s : Fin r → ℝ) (g : AdelicGL F r) :
    iwasawaWeight F r s g = Real.exp (∑ j, s j * iwasawaLog F r g j) := by
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [Real.rpow_def_of_pos (valℝ_pos (iwasawaNorm F r j g)), mul_comm]
  rfl

/-- The diagonal modulus as the exponential of its pairing with the log idele norms. -/
theorem diagonalModulus_eq_exp_sum (d : Fin r → Ideles F) :
    valℝ (diagonalModulus F r d) = Real.exp
      (∑ j, (2 * borelRho r j) * Real.log (valℝ (IdeleAbsoluteValue.full F (d j)))) := by
  let a (j : Fin r) : ℝ := valℝ (IdeleAbsoluteValue.full F (d j))
  have ha (j : Fin r) : 0 < a j := valℝ_pos _
  apply Real.log_injOn_pos (valℝ_pos (diagonalModulus F r d)) (Real.exp_pos _)
  rw [Real.log_exp, diagonalModulus_eq_prod_Ioi]
  simp only [NNReal.coe_prod, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    NNReal.coe_mul, NNReal.coe_inv]
  change Real.log (∏ i, ∏ j ∈ Finset.Ioi i, a i / a j) = _
  calc
    _ = ∑ i, ∑ j ∈ Finset.Ioi i, (Real.log (a i) - Real.log (a j)) := by
      rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j _ => div_pos (ha i) (ha j)).ne')]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.log_prod (fun j _ => (div_pos (ha i) (ha j)).ne')]
      exact Finset.sum_congr rfl fun j _ => Real.log_div (ha i).ne' (ha j).ne'
    _ = _ := sum_positiveRoots r (fun i => Real.log (a i))

private def extendByZero {r : ℕ} (x : Fin r → ℝ) (j : ℕ) : ℝ :=
  if h : j < r then x ⟨j, h⟩ else 0

private def prefixSum {r : ℕ} (z : Fin r → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, extendByZero z j

private theorem prefixSum_zero (z : Fin r → ℝ) : prefixSum z 0 = 0 := by
  simp [prefixSum]

private theorem prefixSum_succ (z : Fin r → ℝ) (k : ℕ) :
    prefixSum z (k + 1) = prefixSum z k + extendByZero z k :=
  Finset.sum_range_succ _ _

private theorem prefixSum_eq_sum_Iio (z : Fin r → ℝ) (i : Fin r) :
    prefixSum z i.val = ∑ j ∈ Finset.Iio i, z j := by
  rw [prefixSum, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => by simp [extendByZero, j.isLt]

private theorem prefixSum_rank (z : Fin r → ℝ) : prefixSum z r = ∑ j, z j :=
  (Finset.sum_fin_eq_sum_range z).symm

private def cutGap {r : ℕ} (s : Fin r → ℝ) (i : Fin (r - 1)) : ℝ :=
  extendByZero s i.val - extendByZero s (i.val + 1)

private theorem sum_mul_eq_cutGap (s z : Fin r → ℝ) (hz : ∑ j, z j = 0) :
    (∑ j, s j * z j) = ∑ i, cutGap s i * prefixSum z (i.val + 1) := by
  have h := Finset.sum_range_by_parts (extendByZero s) (extendByZero z) r
  simp only [smul_eq_mul] at h
  change (∑ i ∈ Finset.range r, extendByZero s i * extendByZero z i) =
    extendByZero s (r - 1) * prefixSum z r -
      ∑ i ∈ Finset.range (r - 1),
        (extendByZero s (i + 1) - extendByZero s i) * prefixSum z (i + 1) at h
  rw [prefixSum_rank, hz, mul_zero, zero_sub, ← Finset.sum_neg_distrib] at h
  simp only [← neg_mul, neg_sub] at h
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [cutGap, extendByZero, Fin.isLt, dite_eq_left] using h

private theorem cutGap_pos (l : Fin r → ℝ)
    (hl : ∀ i j : Fin r, j.val = i.val + 1 → 1 < l i - l j) (i : Fin (r - 1)) :
    0 < cutGap (fun j => l j - borelRho r j) i := by
  have hi := i.isLt
  have h₀ : i.val < r := by omega
  have h₁ : i.val + 1 < r := by omega
  have h := hl ⟨i.val, h₀⟩ ⟨i.val + 1, h₁⟩ rfl
  have hρ := borelRho_sub_of_succ r (i := ⟨i.val, h₀⟩) (j := ⟨i.val + 1, h₁⟩) rfl
  simp only [cutGap, extendByZero, h₀, h₁, dite_eq_left]
  linarith

private def bandIndex {r : ℕ} (L : ℝ) (z : Fin r → ℝ) (i : Fin (r - 1)) : ℕ :=
  ⌊L - prefixSum z (i.val + 1)⌋₊

private theorem coordinates_close_of_bandIndex_eq (L : ℝ) (z w : Fin r → ℝ)
    (hzt : ∑ j, z j = 0) (hwt : ∑ j, w j = 0)
    (hz : ∀ i : Fin (r - 1), prefixSum z (i.val + 1) ≤ L)
    (hw : ∀ i : Fin (r - 1), prefixSum w (i.val + 1) ≤ L)
    (hband : bandIndex L z = bandIndex L w) (j : Fin r) :
    |z j - w j| ≤ 2 := by
  have hprefix (k : ℕ) (hk : k ≤ r) : |prefixSum z k - prefixSum w k| ≤ 1 := by
    by_cases h₀ : k = 0
    · subst k
      simp [prefixSum_zero]
    by_cases hr : k = r
    · subst k
      simp [prefixSum_rank, hzt, hwt]
    let i : Fin (r - 1) := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by dsimp [i]; omega
    have hzi := hz i
    have hwi := hw i
    rw [hi] at hzi hwi
    have he := congrFun hband i
    change ⌊L - prefixSum z (i.val + 1)⌋₊ = ⌊L - prefixSum w (i.val + 1)⌋₊ at he
    rw [hi] at he
    have hzlo := Nat.floor_le (sub_nonneg.mpr hzi)
    have hzhi := Nat.lt_floor_add_one (L - prefixSum z k)
    have hwlo := Nat.floor_le (sub_nonneg.mpr hwi)
    have hwhi := Nat.lt_floor_add_one (L - prefixSum w k)
    rw [he] at hzlo hzhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₀ := abs_le.mp (hprefix j.val j.isLt.le)
  have h₁ := abs_le.mp (hprefix (j.val + 1) j.isLt)
  simp only [prefixSum_succ, extendByZero, j.isLt, dite_eq_left] at h₁
  exact abs_le.mpr ⟨by linarith [h₀.2, h₁.1], by linarith [h₀.1, h₁.2]⟩

private theorem sum_mul_le_of_coordinates_close (s z w : Fin r → ℝ)
    (h : ∀ j, |z j - w j| ≤ 2) :
    (∑ j, s j * z j) ≤ 2 * (∑ j, |s j|) + ∑ j, s j * w j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hdiff : s j * (z j - w j) ≤ |s j| * 2 := calc
    _ ≤ |s j * (z j - w j)| := le_abs_self _
    _ = |s j| * |z j - w j| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
  linarith

private theorem sum_mul_le_of_bandIndex (s z : Fin r → ℝ) (L : ℝ)
    (ht : ∑ j, z j = 0) (hz : ∀ i : Fin (r - 1), prefixSum z (i.val + 1) ≤ L)
    (hs : ∀ i, 0 ≤ cutGap s i) :
    (∑ j, s j * z j) ≤ (∑ i, cutGap s i * L) -
      ∑ i, cutGap s i * (bandIndex L z i : ℝ) := by
  rw [sum_mul_eq_cutGap r s z ht, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hs i)
  have hfloor : (bandIndex L z i : ℝ) ≤ L - prefixSum z (i.val + 1) :=
    Nat.floor_le (sub_nonneg.mpr (hz i))
  linarith

private theorem ofReal_exp_neg_sum_mul {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) :
    ENNReal.ofReal (Real.exp (-(∑ i, a i * (m i : ℝ)))) =
      ∏ i, ENNReal.ofReal (Real.exp (-a i)) ^ m i := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  apply Finset.prod_congr rfl
  intro i _
  rw [show -(a i * (m i : ℝ)) = (m i : ℝ) * -a i by ring, Real.exp_nat_mul,
    ENNReal.ofReal_pow (Real.exp_nonneg _)]

private theorem geometric_tuple_tsum_lt_top {n : ℕ} (a : Fin n → ℝ≥0∞) (ha : ∀ i, a i < 1) :
    (∑' m : Fin n → ℕ, ∏ i, a i ^ m i) < ∞ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq]
    change (∑' m : ℕ × (Fin n → ℕ), ∏ i, a i ^ (Fin.cons m.1 m.2 i)) < ∞
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr (ha 0))
      (ih (fun i => a i.succ) (fun i => ha i.succ))

local notation "Cosets" => RationalParabolicCosets F (BlockShape.singletons r)

omit [NumberField F] in
private theorem injective_borel_mul_out {α : Type u} (q : α → Cosets)
    (hq : Function.Injective q) :
    Function.Injective fun p : (upperTriangularSubgroup r F) × α =>
      p.1.val * Quotient.out (q p.2) := by
  rintro ⟨b, i⟩ ⟨b', i'⟩ h
  change b.val * Quotient.out (q i) = b'.val * Quotient.out (q i') at h
  have he : Quotient.out (q i) * (Quotient.out (q i'))⁻¹ = b.val⁻¹ * b'.val := calc
    _ = b.val⁻¹ * ((b.val * Quotient.out (q i)) * (Quotient.out (q i'))⁻¹) := by group
    _ = _ := by rw [h]; group
  have hmem : Quotient.out (q i) * (Quotient.out (q i'))⁻¹ ∈
      (BlockShape.singletons r).parabolic F := by
    rw [he]
    apply (BlockShape.singletons_mem_parabolic_iff F _).mpr
    exact (upperTriangularSubgroup r F).mul_mem
      ((upperTriangularSubgroup r F).inv_mem b.property) b'.property
  have hm := Quotient.sound (QuotientGroup.rightRel_apply.mpr hmem)
  rw [Quotient.out_eq, Quotient.out_eq] at hm
  obtain rfl : i = i' := hq hm.symm
  exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl

private theorem inverse_diagonalModulus_normSection (g : AdelicGL F r) :
    ((diagonalModulus F r (fun j => IdeleAbsoluteValue.normSection F (iwasawaNorm F r j g)) :
      ℝ≥0) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (Real.exp (-(∑ j, (2 * borelRho r j) * iwasawaLog F r g j))) := by
  have h := diagonalModulus_eq_exp_sum F r
    (fun j => IdeleAbsoluteValue.normSection F (iwasawaNorm F r j g))
  simp only [IdeleAbsoluteValue.full_normSection] at h
  unfold iwasawaLog
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← h, ENNReal.ofReal_coe_nnreal]

/-- The spherical weight of exponent `λ + ρ` is summable on the rational Borel
cosets when `λ - ρ` is strictly dominant. -/
def AdelicBorelWeightSummabilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (r : ℕ) (l : Fin r → ℝ),
    (∀ i j : Fin r, j.val = i.val + 1 → 1 < l i - l j) →
    Summable fun q : RationalParabolicCosets F (BlockShape.singletons r) =>
      iwasawaWeight F r (fun j => l j + borelRho r j) (AdelicGL.rational F r (Quotient.out q))

/-- Sum the spherical weight using the compact-factorization coset count in
each logarithmic band. -/
theorem adelicBorelWeight_summable (l : Fin r → ℝ)
    (hl : ∀ i j : Fin r, j.val = i.val + 1 → 1 < l i - l j) :
    Summable fun q : Cosets =>
      iwasawaWeight F r (fun j => l j + borelRho r j) (AdelicGL.rational F r (Quotient.out q)) := by
  classical
  let g (q : Cosets) := AdelicGL.rational F r (Quotient.out q)
  let z (q : Cosets) := iwasawaLog F r (g q)
  let s (j : Fin r) := l j + borelRho r j
  let t (j : Fin r) := l j - borelRho r j
  let a := cutGap t
  let J := 2 * ∑ j, |s j|
  let weight (q : Cosets) := ENNReal.ofReal (iwasawaWeight F r s (g q))
  obtain ⟨L, _, hL⟩ := exists_rational_iwasawaPrefixLog_le F r
  obtain ⟨C, hC, hcount⟩ := adelicBorelBandCounting.{u, u} F r 2
  let index (q : Cosets) := bandIndex L (z q)
  let geom (m : Fin (r - 1) → ℕ) := ∏ i, ENNReal.ofReal (Real.exp (-a i)) ^ m i
  have htotal (q : Cosets) : ∑ j, z q j = 0 :=
    sum_iwasawaLog_rational F r (Quotient.out q)
  have hprefix (q : Cosets) (i : Fin (r - 1)) : prefixSum (z q) (i.val + 1) ≤ L := by
    let j : Fin r := ⟨i.val + 1, by have := i.isLt; omega⟩
    rw [show i.val + 1 = j.val from rfl, prefixSum_eq_sum_Iio]
    exact hL (Quotient.out q) j
  have ha (i : Fin (r - 1)) : 0 < a i := cutGap_pos r l hl i
  have hdecay (m : Fin (r - 1) → ℕ) :
      (∑' q : index ⁻¹' ({m} : Set _), weight q.val) ≤
        C * ENNReal.ofReal (Real.exp (J + ∑ i, a i * L)) * geom m := by
    by_cases hm : Nonempty (index ⁻¹' ({m} : Set _))
    · let q₀ := Classical.choice hm
      let d (j : Fin r) := IdeleAbsoluteValue.normSection F (iwasawaNorm F r j (g q₀.val))
      have hclose (q : index ⁻¹' ({m} : Set _)) (j : Fin r) : |z q.val j - z q₀.val j| ≤ 2 :=
        coordinates_close_of_bandIndex_eq r L (z q.val) (z q₀.val) (htotal _) (htotal _)
          (hprefix _) (hprefix _) ((Set.mem_singleton_iff.mp q.property).trans
            (Set.mem_singleton_iff.mp q₀.property).symm) j
      have hw (q : index ⁻¹' ({m} : Set _)) :
          weight q.val ≤ ENNReal.ofReal (Real.exp (J + ∑ j, s j * z q₀.val j)) := by
        change ENNReal.ofReal (iwasawaWeight F r s (g q.val)) ≤ _
        rw [iwasawaWeight_eq_exp_sum]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (sum_mul_le_of_coordinates_close r s (z q.val) (z q₀.val) (hclose q)))
      have hexp : -(∑ j, (2 * borelRho r j) * z q₀.val j) + (J + ∑ j, s j * z q₀.val j) =
          J + ∑ j, t j * z q₀.val j := by
        calc
          _ = J + ((∑ j, s j * z q₀.val j) - ∑ j, (2 * borelRho r j) * z q₀.val j) := by ring
          _ = _ := by
            rw [← Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by dsimp [s, t]; ring
      have hdot : (∑ j, t j * z q₀.val j) ≤ (∑ i, a i * L) - ∑ i, a i * (m i : ℝ) := by
        have h := sum_mul_le_of_bandIndex r t (z q₀.val) L (htotal _) (hprefix _)
          (fun i => (ha i).le)
        have hq₀ : index q₀.val = m := Set.mem_singleton_iff.mp q₀.property
        change (∑ j, t j * z q₀.val j) ≤ (∑ i, a i * L) - ∑ i, a i * (index q₀.val i : ℝ) at h
        rwa [hq₀] at h
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun T => ?_
      have hT := hcount (fun q : T => Quotient.out q.val.val)
        (injective_borel_mul_out F r (fun q : T => q.val.val)
          (Subtype.val_injective.comp Subtype.val_injective)) d (by
            intro q j
            change |z q.val.val j - Real.log (valℝ (IdeleAbsoluteValue.full F
              (IdeleAbsoluteValue.normSection F (iwasawaNorm F r j (g q₀.val)))))| ≤ 2
            rw [IdeleAbsoluteValue.full_normSection]
            exact hclose q.val j)
      calc
        _ ≤ ∑ _ ∈ T, ENNReal.ofReal (Real.exp (J + ∑ j, s j * z q₀.val j)) :=
          Finset.sum_le_sum fun q _ => hw q
        _ = (Fintype.card T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (J + ∑ j, s j * z q₀.val j)) := by
          simp [nsmul_eq_mul]
        _ ≤ (C * ((diagonalModulus F r d : ℝ≥0) : ℝ≥0∞)⁻¹) *
            ENNReal.ofReal (Real.exp (J + ∑ j, s j * z q₀.val j)) :=
          mul_le_mul_of_nonneg_right hT zero_le
        _ = C * ENNReal.ofReal (Real.exp (J + ∑ j, t j * z q₀.val j)) := by
          rw [inverse_diagonalModulus_normSection, mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hexp]
        _ ≤ C * ENNReal.ofReal (Real.exp (J + (∑ i, a i * L) - ∑ i, a i * (m i : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le : 0 ≤ C)
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
        _ = _ := by
          rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
            ofReal_exp_neg_sum_mul, ← mul_assoc]
    · have : IsEmpty (index ⁻¹' ({m} : Set _)) := not_nonempty_iff.mp hm
      simp
  have hgeom : (∑' m, geom m) < ∞ :=
    geometric_tuple_tsum_lt_top _ (fun i =>
      ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ha i))))
  have hsum : (∑' q, weight q) < ∞ := by
    rw [← ENNReal.tsum_fiberwise weight index]
    refine (ENNReal.tsum_le_tsum hdecay).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top) hgeom
  exact (ENNReal.summable_toReal hsum.ne).congr (fun q =>
    ENNReal.toReal_ofReal (iwasawaWeight_pos F r s (g q)).le)

theorem adelicBorelWeightSummable : AdelicBorelWeightSummabilityStatement.{u} :=
  fun F _ _ r l hl => adelicBorelWeight_summable F r l hl

end Langlands.Global.PrimitiveAdelicHeight
