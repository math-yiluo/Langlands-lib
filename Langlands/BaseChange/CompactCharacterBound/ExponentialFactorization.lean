import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The adjoint action of a small exponential as a multiple of `ad Z` -/

noncomputable section

namespace Langlands.BaseChange.CompactCharacterBound

open HarmonicAnalysis.UnitConjugation
open scoped Nat NNReal

section Algebra

variable {A : Type*} [Ring A]

/-- The sum `∑_{i < k} Z^i Y Z^(k-1-i)`, which satisfies
`Z c_k - c_k Z = Z^k Y - Y Z^k`. -/
def commutatorPowerSum (Z Y : A) (k : ℕ) : A :=
  ∑ i ∈ Finset.range k, Z ^ i * Y * Z ^ (k - 1 - i)

theorem mul_commutatorPowerSum_sub (Z Y : A) (k : ℕ) :
    Z * commutatorPowerSum Z Y k - commutatorPowerSum Z Y k * Z = Z ^ k * Y - Y * Z ^ k := by
  let f : ℕ → A := fun i => Z ^ i * Y * Z ^ (k - i)
  have h1 : Z * commutatorPowerSum Z Y k = ∑ i ∈ Finset.range k, f (i + 1) := by
    rw [commutatorPowerSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, ← mul_assoc, ← pow_succ']
    rw [show k - 1 - i = k - (i + 1) by omega]
  have h2 : commutatorPowerSum Z Y k * Z = ∑ i ∈ Finset.range k, f i := by
    rw [commutatorPowerSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [f, mul_assoc, ← pow_succ]
    rw [show k - 1 - i + 1 = k - i by omega]
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub]
  simp [f]

theorem commutatorPowerSum_add (Z Y₁ Y₂ : A) (k : ℕ) :
    commutatorPowerSum Z (Y₁ + Y₂) k = commutatorPowerSum Z Y₁ k + commutatorPowerSum Z Y₂ k := by
  simp only [commutatorPowerSum, mul_add, add_mul, Finset.sum_add_distrib]

theorem commutatorPowerSum_smul {F : Type*} [CommRing F] [Algebra F A] (Z Y : A) (a : F)
    (k : ℕ) : commutatorPowerSum Z (a • Y) k = a • commutatorPowerSum Z Y k := by
  simp only [commutatorPowerSum, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]

theorem commutatorPowerSum_commutator (Z Y : A) (k : ℕ) :
    commutatorPowerSum Z (Z * Y - Y * Z) k =
      Z * commutatorPowerSum Z Y k - commutatorPowerSum Z Y k * Z := by
  rw [commutatorPowerSum, commutatorPowerSum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ W : A, Z ^ i * (Z * W) = Z * (Z ^ i * W) :=
    fun W => (Commute.self_pow Z i).symm.left_comm W
  have h2 : Z * Z ^ (k - 1 - i) = Z ^ (k - 1 - i) * Z := (Commute.self_pow Z _).eq
  simp only [mul_sub, sub_mul, mul_assoc, h1, h2]

end Algebra

section Norm

variable {A : Type*} [NormedRing A]

theorem norm_pow_mul_le (Z Y : A) (i : ℕ) : ‖Z ^ i * Y‖ ≤ ‖Z‖ ^ i * ‖Y‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    calc ‖Z * (Z ^ i * Y)‖ ≤ ‖Z‖ * ‖Z ^ i * Y‖ := norm_mul_le _ _
      _ ≤ ‖Z‖ * (‖Z‖ ^ i * ‖Y‖) := by gcongr
      _ = ‖Z‖ ^ (i + 1) * ‖Y‖ := by ring

theorem norm_mul_pow_le (Y Z : A) (j : ℕ) : ‖Y * Z ^ j‖ ≤ ‖Y‖ * ‖Z‖ ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    calc ‖Y * Z ^ j * Z‖ ≤ ‖Y * Z ^ j‖ * ‖Z‖ := norm_mul_le _ _
      _ ≤ ‖Y‖ * ‖Z‖ ^ j * ‖Z‖ := by gcongr
      _ = ‖Y‖ * ‖Z‖ ^ (j + 1) := by ring

theorem norm_commutatorPowerSum_le [IsUltrametricDist A] (Z Y : A) (k : ℕ) :
    ‖commutatorPowerSum Z Y k‖ ≤ ‖Z‖ ^ (k - 1) * ‖Y‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  calc ‖Z ^ i * Y * Z ^ (k - 1 - i)‖ ≤ ‖Z ^ i * Y‖ * ‖Z‖ ^ (k - 1 - i) := norm_mul_pow_le _ _ _
    _ ≤ ‖Z‖ ^ i * ‖Y‖ * ‖Z‖ ^ (k - 1 - i) := by gcongr; exact norm_pow_mul_le _ _ _
    _ = ‖Z‖ ^ (k - 1) * ‖Y‖ := by
      rw [mul_right_comm, ← pow_add, show i + (k - 1 - i) = k - 1 by omega]

end Norm

section Exponential

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]

/-- A lower bound `r^n ≤ ‖n!‖` with `r > 0` for the norms of factorials in an ultrametric field of
characteristic zero (the same argument as the Library's positive-radius proof for the
exponential series). -/
theorem exists_pow_le_norm_factorial : ∃ r : ℝ≥0, 0 < r ∧
    ∀ n : ℕ, (r : ℝ) ^ n ≤ ‖(n.factorial : F)‖ := by
  let v := NormedField.valuation (K := F)
  let O := v.valuationSubring
  let k := IsLocalRing.ResidueField O
  let p := ringChar k
  have hchar : ∀ n : ℕ, p ∣ n ↔ ‖(n : F)‖ < 1 := by
    intro n
    rw [← CharP.cast_eq_zero_iff k p, ← map_natCast (IsLocalRing.residue O),
      IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    change ‖O.subtype (n : O)‖₊ < 1 ↔ _
    rw [map_natCast O.subtype n, ← NNReal.coe_lt_coe, NNReal.coe_one]
    rfl
  have hprime := CharP.char_is_prime_or_zero k p
  rcases hprime with hp | hp
  · let : Fact p.Prime := ⟨hp⟩
    have hp₀ : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpn : 0 < ‖(p : F)‖₊ := nnnorm_pos.mpr hp₀
    refine ⟨‖(p : F)‖₊, hpn, fun n => ?_⟩
    obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p hp.ne_one
    have hm₀ : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
    have hn : ‖(m : F)‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one F m)
      (not_lt.mp (fun h => hm ((hchar m).2 h)))
    have hen : e ≤ n := by
      have h := padicValNat_factorial_le p n
      rw [he, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hm₀, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hm, add_zero] at h
      exact h
    rw [he, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hn, mul_one]
    exact pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F p) hen
  · refine ⟨1, zero_lt_one, fun n => ?_⟩
    simp only [NNReal.coe_one, one_pow]
    apply not_lt.mp
    intro h
    exact n.factorial_ne_zero (by simpa only [hp, zero_dvd_iff] using (hchar n.factorial).2 h)

variable {F} (A : Type*) [NormedRing A] [NormedAlgebra F A] [IsUltrametricDist A] [CompleteSpace A]

/-- **The adjoint action of a small exponential.** There are `ε > 0` and `c ≠ 0` in `F` such
that for `‖Z‖ < ε` the commutator map `ad(exp Z) : Y ↦ exp Z · Y - Y · exp Z` factors as
`ad Z ∘ Φ` with `Φ` commuting with `ad Z` and `‖Φ Y‖ ≤ ‖c‖ ‖Y‖`. Here
`Φ Y = ∑_{k ≥ 1} (k!)⁻¹ ∑_{i < k} Z^i Y Z^(k-1-i)`. -/
theorem exists_adjointEndomorphism_exp_factorization :
    ∃ ε > 0, ∃ c : F, c ≠ 0 ∧ ∀ Z : A, ‖Z‖ < ε → ∃ Φ : A →ₗ[F] A,
      Commute (adjointEndomorphism F Z) Φ ∧ (∀ Y, ‖Φ Y‖ ≤ ‖c‖ * ‖Y‖) ∧
        adjointEndomorphism F (NormedSpace.exp Z) = adjointEndomorphism F Z * Φ := by
  obtain ⟨r, hr, hb⟩ := exists_pow_le_norm_factorial F
  obtain ⟨ρ, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (exponentialPositiveRadius F A)
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm F ((r : ℝ)⁻¹)
  have hc0 : c ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hr').trans hc)
  refine ⟨min r ρ, lt_min hr' hρ, c, hc0, fun Z hZ => ?_⟩
  have hZr : ‖Z‖ < r := hZ.trans_le (min_le_left _ _)
  have hZρ : ‖Z‖ < ρ := hZ.trans_le (min_le_right _ _)
  set q : ℝ := ‖Z‖ / r with hq
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hr'.le
  have hq1 : q < 1 := (div_lt_one hr').mpr hZr
  -- the terms of the series defining `Φ`
  let t : A → ℕ → A := fun Y k => ((k ! : F)⁻¹) • commutatorPowerSum Z Y k
  have hfact (k : ℕ) : ‖((k ! : F)⁻¹)‖ ≤ ((r : ℝ)⁻¹) ^ k := by
    have hk : 0 < ‖(k ! : F)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    rw [norm_inv, inv_pow]
    exact inv_anti₀ (pow_pos hr' k) (hb k)
  have hterm (Y : A) (k : ℕ) : ‖t Y (k + 1)‖ ≤ (r : ℝ)⁻¹ * ‖Y‖ * q ^ k := by
    calc ‖t Y (k + 1)‖ ≤ ‖(((k + 1) ! : F)⁻¹)‖ * ‖commutatorPowerSum Z Y (k + 1)‖ :=
          norm_smul_le _ _
      _ ≤ ((r : ℝ)⁻¹) ^ (k + 1) * (‖Z‖ ^ k * ‖Y‖) := by
          gcongr
          · exact hfact _
          · simpa using norm_commutatorPowerSum_le Z Y (k + 1)
      _ = (r : ℝ)⁻¹ * ‖Y‖ * q ^ k := by
          rw [hq, div_pow, inv_pow, pow_succ]
          field_simp
  have hterm0 (Y : A) : t Y 0 = 0 := by simp [t, commutatorPowerSum]
  have hsum (Y : A) : Summable (t Y) := by
    refine (summable_nat_add_iff 1).mp ?_
    exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
      (fun k => hterm Y k)
  have hbound (Y : A) : ‖∑' k, t Y k‖ ≤ ‖c‖ * ‖Y‖ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    rcases k with - | k
    · rw [hterm0, norm_zero]
      positivity
    · calc ‖t Y (k + 1)‖ ≤ (r : ℝ)⁻¹ * ‖Y‖ * q ^ k := hterm Y k
        _ ≤ (r : ℝ)⁻¹ * ‖Y‖ * 1 := by gcongr; exact pow_le_one₀ hq0 hq1.le
        _ ≤ ‖c‖ * ‖Y‖ := by rw [mul_one]; gcongr
  let Φ : A →ₗ[F] A :=
    { toFun := fun Y => ∑' k, t Y k
      map_add' := fun Y₁ Y₂ => by
        rw [← (hsum Y₁).tsum_add (hsum Y₂)]
        exact tsum_congr fun k => by simp only [t, commutatorPowerSum_add, smul_add]
      map_smul' := fun a Y => by
        rw [RingHom.id_apply, ← (hsum Y).tsum_const_smul a]
        exact tsum_congr fun k => by simp only [t, commutatorPowerSum_smul, smul_comm a] }
  have hΦ (Y : A) : Φ Y = ∑' k, t Y k := rfl
  -- `ad Z ∘ Φ` is the termwise commutator
  have hadΦ (Y : A) : adjointEndomorphism F Z (Φ Y) =
      ∑' k, ((k ! : F)⁻¹) • (Z ^ k * Y - Y * Z ^ k) := by
    rw [adjointEndomorphism_apply, hΦ, ← (hsum Y).tsum_mul_left, ← (hsum Y).tsum_mul_right,
      ← ((hsum Y).mul_left Z).tsum_sub ((hsum Y).mul_right Z)]
    refine tsum_congr fun k => ?_
    simp only [t, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_commutatorPowerSum_sub]
  refine ⟨Φ, ?_, hbound, ?_⟩
  · ext Y
    simp only [Module.End.mul_apply]
    rw [hadΦ, hΦ]
    refine tsum_congr fun k => ?_
    simp only [t, adjointEndomorphism_apply, commutatorPowerSum_commutator,
      mul_commutatorPowerSum_sub]
  · ext Y
    rw [Module.End.mul_apply, hadΦ, adjointEndomorphism_apply]
    have hmem : Z ∈ Metric.eball (0 : A) (NormedSpace.expSeries F A).radius := by
      rw [Metric.mem_eball, edist_zero_right]
      calc (‖Z‖₊ : ENNReal) < ρ := by exact_mod_cast hZρ
        _ < _ := hρR
    have hs := NormedSpace.expSeries_summable_of_mem_ball' (𝕂 := F) Z hmem
    rw [congrFun (NormedSpace.exp_eq_tsum F) Z, ← hs.tsum_mul_right, ← hs.tsum_mul_left,
      ← (hs.mul_right Y).tsum_sub (hs.mul_left Y)]
    refine tsum_congr fun k => ?_
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub]

omit [CompleteSpace A] in
/-- **Small exponentials.** There is `ε > 0` such that every `Z` with `‖Z‖ < ε` lies in the
ball whose radius is the radius of the formal exponential series, and the value
`NormedSpace.exp Z` (the `tsum` of the series) satisfies `‖exp Z‖ ≤ max ‖1‖ 1`. Completeness of
`A` is not assumed; when `A` is complete the series converges at such `Z`. -/
theorem exists_norm_exp_le :
    ∃ ε > 0, ∀ Z : A, ‖Z‖ < ε →
      Z ∈ Metric.eball (0 : A) (NormedSpace.expSeries F A).radius ∧
        ‖NormedSpace.exp Z‖ ≤ max ‖(1 : A)‖ 1 := by
  obtain ⟨r, hr, hb⟩ := exists_pow_le_norm_factorial F
  obtain ⟨ρ, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (exponentialPositiveRadius F A)
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨min r ρ, lt_min hr' hρ, fun Z hZ => ?_⟩
  have hZr : ‖Z‖ < r := hZ.trans_le (min_le_left _ _)
  have hZρ : ‖Z‖ < ρ := hZ.trans_le (min_le_right _ _)
  have hmem : Z ∈ Metric.eball (0 : A) (NormedSpace.expSeries F A).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    calc (‖Z‖₊ : ENNReal) < ρ := by exact_mod_cast hZρ
      _ < _ := hρR
  refine ⟨hmem, ?_⟩
  rw [congrFun (NormedSpace.exp_eq_tsum F) Z]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
  rcases k with - | k
  · simp
  · calc ‖(((k + 1) ! : F)⁻¹) • Z ^ (k + 1)‖
          ≤ ‖(((k + 1) ! : F)⁻¹)‖ * ‖Z ^ (k + 1)‖ := norm_smul_le _ _
      _ ≤ ((r : ℝ) ^ (k + 1))⁻¹ * ‖Z‖ ^ (k + 1) := by
          gcongr
          · rw [norm_inv]
            exact inv_anti₀ (pow_pos hr' _) (hb _)
          · exact norm_pow_le' Z k.succ_pos
      _ = (‖Z‖ / r) ^ (k + 1) := by rw [div_pow, div_eq_inv_mul]
      _ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hr').mpr hZr.le)
      _ ≤ max ‖(1 : A)‖ 1 := le_max_right _ _

end Exponential

end Langlands.BaseChange.CompactCharacterBound
