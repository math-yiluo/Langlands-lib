import Langlands.Geometry.Manifold.LieGroupPowerExpansion
import Langlands.Representation.Archimedean.CompactLocalizingWeight
import Langlands.Representation.Archimedean.FiniteWeightPowerSpan
import Mathlib.Analysis.Complex.Exponential

/-! # Concentration of normalized powers of finite compact weights -/

open Langlands.CompactRepresentativeWeights Langlands.Geometry.Manifold MeasureTheory
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.Archimedean

section Normalization

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  (ν : Measure K) (w : C(K, ℂ))

local notation "mass(" n ")" => (∫ k, ‖(w ^ n) k‖ ^ 2 ∂ν)

/-- Normalize an even power by the squared `L²` mass of the corresponding
half power. This gives a probability density when the weight is real and
has positive `L²` mass. -/
noncomputable def normalizedEvenPower (n : ℕ) : C(K, ℂ) :=
  (↑(mass(n))⁻¹ : ℂ) • w ^ (2 * n)

theorem normalizedEvenPower_apply (n : ℕ) (k : K) (hr : w k = ((w k).re : ℂ)) :
    normalizedEvenPower ν w n k = (↑((mass(n))⁻¹ * (w k).re ^ (2 * n)) : ℂ) := by
  have hpow : w k ^ (2 * n) = (↑((w k).re ^ (2 * n)) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact congrArg (· ^ (2 * n)) hr
  change (↑(mass(n))⁻¹ : ℂ) * w k ^ (2 * n) = _
  rw [hpow, Complex.ofReal_mul]

variable [Group K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

private theorem inverse_evenPower_mass_le (hw : w ∈ finiteWeights (K := K)) (h1 : w 1 = 1) :
    ∃ d : ℕ, ∀ n : ℕ, 0 < mass(n) ∧ (mass(n))⁻¹ ≤ ((n : ℝ) + 1) ^ d := by
  obtain ⟨d, hd⟩ := exists_pow_l2_mass_lower_bound ν w hw h1
  refine ⟨d, fun n ↦ ?_⟩
  have hm : 0 < mass(n) := by
    by_contra! h
    have hprod := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ((n : ℝ) + 1) ^ d) h
    linarith [hd n]
  refine ⟨hm, ?_⟩
  simpa only [one_div] using (div_le_iff₀ hm).mpr (hd n)

theorem normalizedEvenPower_probability
    (hw : w ∈ finiteWeights (K := K)) (h1 : w 1 = 1)
    (hreal : ∀ k, w k = ((w k).re : ℂ) ∧ 0 ≤ (w k).re) (n : ℕ) :
    (∀ k, normalizedEvenPower ν w n k = (↑‖normalizedEvenPower ν w n k‖ : ℂ)) ∧
      (∫ k, ‖normalizedEvenPower ν w n k‖ ∂ν) = 1 := by
  obtain ⟨_, hmass⟩ := inverse_evenPower_mass_le ν w hw h1
  have hm := (hmass n).1
  have hnorm (k : K) : ‖normalizedEvenPower ν w n k‖ = (mass(n))⁻¹ * (w k).re ^ (2 * n) := by
    rw [normalizedEvenPower_apply ν w n k (hreal k).1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm.le) (pow_nonneg (hreal k).2 _))]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [hnorm, normalizedEvenPower_apply ν w n k (hreal k).1]
  have hp : (∫ k, (w k).re ^ (2 * n) ∂ν) = mass(n) := by
    apply integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    have hnormw : ‖w k‖ = (w k).re := calc
      ‖w k‖ = ‖((w k).re : ℂ)‖ := congrArg (fun z : ℂ ↦ ‖z‖) (hreal k).1
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hreal k).2]
    rw [ContinuousMap.pow_apply, norm_pow, hnormw, Nat.mul_comm, pow_mul]
  simp_rw [hnorm]
  rw [integral_const_mul, hp, inv_mul_cancel₀ hm.ne']

end Normalization

section Concentration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [ChartedSpace H G] [LieGroup I ∞ G]
  (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

local notation "e" => extChartAt I (1 : G)

include ν in
/-- The gap from one is bounded below by a reciprocal fourth power outside
the identity chart balls of radii `r / (m + 1)`. -/
theorem exists_localizingWeight_chartGap :
    ∃ (r δ : ℝ) (w : C(K, ℂ)), 0 < r ∧ 0 < δ ∧ w ∈ finiteWeights (K := K) ∧ w 1 = 1 ∧
      (∀ k, w k = ((w k).re : ℂ) ∧ 0 ≤ (w k).re ∧ (w k).re ≤ 1) ∧
      ∀ (m : ℕ) (k : K), (k : G) ∉ identityChartBall I (r / ((m : ℝ) + 1)) →
        δ / ((m : ℝ) + 1) ^ 4 ≤ 1 - (w k).re := by
  obtain ⟨r, hr, hexit⟩ := exists_identityChartBall_fourthPower_exit (G := G) I
  let U : Set K := Subtype.val ⁻¹' identityChartBall I r
  obtain ⟨w, hw, h1, hreal, hpow, δ, hδ, hgap⟩ :=
    exists_localizingWeight_of_open_nhds_one ν
      ((isOpen_identityChartBall I r).preimage continuous_subtype_val)
      (show (1 : K) ∈ U from one_mem_identityChartBall I hr)
  refine ⟨r, δ / 16, w, hr, by positivity, hw, h1, hreal, fun m k hk ↦ ?_⟩
  let u := (m : ℝ) + 1
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg m)
  by_cases hk' : k ∈ U
  · have hne : (k : G) ≠ 1 := fun h ↦
      hk (h ▸ one_mem_identityChartBall I (div_pos hr hu))
    obtain ⟨j, hj, hjr⟩ := hexit (k : G) hk' hne
    have hsource : (k : G) ∈ (e).source := hk'.1
    have hd : r / u ≤ ‖e (k : G) - e 1‖ := le_of_not_gt fun hd ↦ by
      apply hk
      refine ⟨hsource, ?_⟩
      change dist (e (k : G)) (e 1) < r / u
      rwa [dist_eq_norm]
    have hj₂ : (2 : ℝ) ^ j ≤ u := by
      have h := (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 : ℝ) ^ j)).trans hjr
      rw [← mul_div_assoc] at h
      have h' := (div_le_iff₀ hu).mp h
      exact (mul_le_mul_iff_left₀ hr).mp (by rwa [mul_comm r u] at h')
    have hj₄ : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have hcoeff : (↑((4 : ℕ) ^ (j + 1)) : ℝ) ^ 2 ≤ 16 * u ^ 4 := calc
      _ = 16 * ((2 : ℝ) ^ j) ^ 4 := by
        push_cast
        rw [pow_succ (4 : ℝ) j, hj₄]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj₂ _) (by norm_num)
    have hjK : k ^ (4 ^ (j + 1)) ∉ U := by
      simpa only [U, Set.mem_preimage, Subgroup.coe_pow] using hj
    have h := (hgap _ hjK).trans ((hpow k _).trans
      (mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr (hreal k).2.2)))
    change (δ / 16) / u ^ 4 ≤ _
    rw [div_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)
  · have hden : 1 ≤ 16 * u ^ 4 := by
      have hu₄ : 1 ≤ u ^ 4 := one_le_pow₀ hu₁
      nlinarith
    exact (div_div δ 16 (u ^ 4)).le.trans
      ((div_le_self hδ.le hden).trans (hgap k hk'))

private theorem pow_mul_exp_neg_le_div (a u : ℝ) (ha : 0 < a) (hu : 0 < u) (p s : ℕ) :
    u ^ p * Real.exp (-(a * u)) ≤ (↑(p + s).factorial : ℝ) / a ^ (p + s) / u ^ s := by
  have hf : 0 < ((p + s).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (a * u) (mul_nonneg ha.le hu.le) (p + s))
  apply (le_div_iff₀ (pow_pos hu _)).mpr
  apply (le_div_iff₀ (pow_pos ha _)).mpr
  calc
    u ^ p * Real.exp (-(a * u)) * u ^ s * a ^ (p + s) =
        (a * u) ^ (p + s) * Real.exp (-(a * u)) := by rw [mul_pow, pow_add u]; ring
    _ ≤ Real.exp (a * u) * (↑(p + s).factorial : ℝ) * Real.exp (-(a * u)) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [mul_comm (Real.exp (a * u)), mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]

include ν in
/-- Normalized even powers of degree `2 * (m + 1)^5` concentrate at the
identity. Outside the chart ball of radius `r/(m+1)` their values are bounded
by any prescribed reciprocal power of `m + 1`. -/
theorem exists_normalizedEvenPower_chartTail :
    ∃ (r : ℝ) (w : C(K, ℂ)), 0 < r ∧ w ∈ finiteWeights (K := K) ∧
      (∀ n, (∀ k, normalizedEvenPower ν w n k = (↑‖normalizedEvenPower ν w n k‖ : ℂ)) ∧
        (∫ k, ‖normalizedEvenPower ν w n k‖ ∂ν) = 1) ∧
      ∀ s : ℕ, ∃ C > 0, ∀ (m : ℕ) (k : K),
        (k : G) ∉ identityChartBall I (r / ((m : ℝ) + 1)) →
        ‖normalizedEvenPower ν w ((m + 1) ^ 5) k‖ ≤ C / ((m : ℝ) + 1) ^ s := by
  obtain ⟨r, δ, w, hr, hδ, hw, h1, hreal, hgap⟩ := exists_localizingWeight_chartGap I K ν
  obtain ⟨d, hmass⟩ := inverse_evenPower_mass_le ν w hw h1
  refine ⟨r, w, hr, hw, normalizedEvenPower_probability ν w hw h1
    (fun k ↦ ⟨(hreal k).1, (hreal k).2.1⟩), fun s ↦ ?_⟩
  let C := (2 : ℝ) ^ d * (↑(5 * d + s).factorial : ℝ) / δ ^ (5 * d + s)
  refine ⟨C, by dsimp [C]; positivity, fun m k hk ↦ ?_⟩
  let u := (m : ℝ) + 1
  let n : ℕ := (m + 1) ^ 5
  have hnu : (n : ℝ) = u ^ 5 := by dsimp [n, u]; push_cast; rfl
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hle : (w k).re ≤ Real.exp (-(δ / u ^ 4)) := by
    have h := hgap m k hk
    have hexp := Real.add_one_le_exp ((w k).re - 1)
    exact (by linarith : (w k).re ≤ Real.exp ((w k).re - 1)).trans
      (Real.exp_le_exp.mpr (by dsimp [u]; linarith))
  have hp : (w k).re ^ (2 * n) ≤ Real.exp (-(δ * u)) := calc
    _ ≤ (Real.exp (-(δ / u ^ 4))) ^ (2 * n) := pow_le_pow_left₀ (hreal k).2.1 hle _
    _ = Real.exp (-(2 * (δ * u))) := by
      rw [← Real.exp_nat_mul, Nat.cast_mul, hnu]
      congr 1
      field_simp
      norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_pos hδ hu])
  have hn : ((n : ℝ) + 1) ^ d ≤ 2 ^ d * u ^ (5 * d) := by
    rw [hnu, pow_mul, ← mul_pow]
    have hu₅ : 1 ≤ u ^ 5 := one_le_pow₀ hu₁
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  change ‖normalizedEvenPower ν w n k‖ ≤ C / u ^ s
  rw [normalizedEvenPower_apply ν w n k (hreal k).1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hmass n).1.le) (pow_nonneg (hreal k).2.1 _))]
  calc
    _ ≤ ((n : ℝ) + 1) ^ d * Real.exp (-(δ * u)) :=
      mul_le_mul (hmass n).2 hp (pow_nonneg (hreal k).2.1 _) (by positivity)
    _ ≤ 2 ^ d * u ^ (5 * d) * Real.exp (-(δ * u)) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = 2 ^ d * (u ^ (5 * d) * Real.exp (-(δ * u))) := by ring
    _ ≤ C / u ^ s := by
      unfold C
      simpa only [mul_div_assoc] using
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_div δ u hδ hu (5 * d) s)
          (by positivity : 0 ≤ (2 : ℝ) ^ d)

end Concentration

end Langlands.Archimedean
