import Batteries.Tactic.OpenPrivate
import Langlands.Global.LeftCosetCompactImageIntegrability
import Langlands.Global.LeftCosetExponentialHeightMoment

/-! # Exponential bounds on quotients with compact factors -/

noncomputable section

universe u v w

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Langlands.Global.LeftCosetSpace

export private exists_measure_set_pow_le from Langlands.Global.LeftCosetExponentialHeightMoment

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The products of two fixed factors with the image of a closed logarithmic ball
between them. -/
def exponentialBox (a : Multiplicative V →ₜ* H) (L R : Set H) (t : ℝ) : Set H :=
  L * (a '' (Multiplicative.ofAdd '' Metric.closedBall (0 : V) t)) * R

variable [FiniteDimensional ℝ V]

/-- An exponential box is compact when its two fixed factor sets are compact. -/
theorem isCompact_exponentialBox (a : Multiplicative V →ₜ* H) {L R : Set H}
    (hL : IsCompact L) (hR : IsCompact R) (t : ℝ) : IsCompact (exponentialBox a L R t) := by
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  exact (hL.mul (((isCompact_closedBall _ _).image continuous_id).image a.continuous)).mul hR

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace H]

omit [IsTopologicalGroup H] [T2Space G] in
/-- For a proper surjective homomorphism, the volumes of the lifted exponential boxes
with integer radii are bounded by a geometric progression. -/
theorem exists_measure_preimage_exponentialBox_le (μ : Measure G) [μ.IsHaarMeasure]
    (p : G →* H) (hp : IsProperMap p) (hps : Function.Surjective p)
    (a : Multiplicative V →ₜ* H) {L R : Set H} (hL : IsCompact L) (hR : IsCompact R) :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ n : ℕ,
      μ (p ⁻¹' exponentialBox a L R ((n : ℝ) + 1)) ≤ M * (A : ℝ≥0∞) ^ n := by
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨D₀, hD₀, hD₀₁⟩ := exists_compact_mem_nhds (1 : H)
  let U := a '' (Multiplicative.ofAdd '' Metric.closedBall (0 : V) 1)
  let B := D₀ ∪ (L ∪ R) ∪ U
  let D := p ⁻¹' B
  have hB : IsCompact B := (hD₀.union (hL.union hR)).union
    (((isCompact_closedBall _ _).image continuous_id).image a.continuous)
  have hD : IsCompact D := hp.isCompact_preimage hB
  have hD₁ : D ∈ 𝓝 (1 : G) := by
    apply hp.continuous.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact mem_of_superset hD₀₁ (fun _ hx => Or.inl (Or.inl hx))
  obtain ⟨A, hA, hpow⟩ := exists_measure_set_pow_le (ν := μ) hD hD₁
  refine ⟨A, hA, (A : ℝ≥0∞) ^ (2 : ℕ) * μ D,
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hD.measure_lt_top,
    fun n => ?_⟩
  have hsubset : p ⁻¹' exponentialBox a L R ((n : ℝ) + 1) ⊆ D ^ (n + 3) := by
    intro g hg
    change p g ∈ L * (a '' (Multiplicative.ofAdd '' Metric.closedBall (0 : V) _)) * R at hg
    rcases hg with ⟨_, ⟨l, hl, _, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, r, hr, hg⟩
    let y := ((n : ℝ) + 1)⁻¹ • x
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hy : ‖y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
      exact (inv_mul_le_one₀ hn).mpr (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
    have hxy : (n + 1) • y = x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, smul_smul,
        mul_inv_cancel₀ hn.ne', one_smul]
    have ha : a (Multiplicative.ofAdd x) = a (Multiplicative.ofAdd y) ^ (n + 1) := by
      rw [← map_pow]
      exact congrArg a (congrArg Multiplicative.ofAdd hxy).symm
    obtain ⟨l', hl'⟩ := hps l
    obtain ⟨y', hy'⟩ := hps (a (Multiplicative.ofAdd y))
    let r' := (l' * y' ^ (n + 1))⁻¹ * g
    have heq : l' * y' ^ (n + 1) * r' = g := mul_inv_cancel_left _ _
    have hleft : l' ∈ D := Or.inl (Or.inr (Or.inl (hl' ▸ hl)))
    have hmid : y' ∈ D := Or.inr ⟨_, ⟨y, by simpa only [Metric.mem_closedBall, dist_zero_right] using hy,
      rfl⟩, hy'.symm⟩
    have hright : r' ∈ D := by
      have he : p r' = r := by
        rw [show r' = (l' * y' ^ (n + 1))⁻¹ * g from rfl, map_mul, map_inv, map_mul,
          map_pow, hl', hy', ← ha, ← hg, inv_mul_cancel_left]
      exact Or.inl (Or.inr (Or.inr (he ▸ hr)))
    rw [← heq, show n + 3 = 1 + (n + 1) + 1 by omega, pow_add, pow_add, pow_one]
    exact Set.mul_mem_mul (Set.mul_mem_mul hleft (Set.pow_mem_pow hmid)) hright
  refine (measure_mono hsubset).trans ((hpow (n + 2)).trans_eq ?_)
  rw [pow_add]
  ac_rfl

variable [SecondCountableTopology G]

/-- Pointwise exponential bounds on representatives in lifted boxes imply a finite
integral on the discrete quotient for sufficiently large decay exponents. The
logarithmic coordinate of the representative can be chosen independently at each point. -/
theorem exists_lintegral_lt_top_of_exponentialBox (Λ : Subgroup G) (hΛ : IsDiscrete (Λ : Set G))
    (μ : Measure G) [μ.IsHaarMeasure] (p : G →* H) (hp : IsProperMap p)
    (hps : Function.Surjective p) (a : Multiplicative V →ₜ* H) {L R : Set H}
    (hL : IsCompact L) (hR : IsCompact R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f : LeftCosetSpace Λ → ℝ≥0∞} {C : ℝ≥0∞}, C < ∞ →
      (∀ z, f z ≠ 0 → ∃ g l k x, mk Λ g = z ∧ l ∈ L ∧ k ∈ R ∧
        p g = l * a (Multiplicative.ofAdd x) * k ∧
        f z ≤ C * ENNReal.ofReal (Real.exp (-c * ‖x‖))) →
      (∫⁻ z, f z ∂discreteQuotientMeasure Λ hΛ μ) < ∞ := by
  obtain ⟨A, hA, M, hM, hvol⟩ := exists_measure_preimage_exponentialBox_le μ p hp hps a hL hR
  have hA₁ : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA₀ : (0 : ℝ) < A := zero_lt_one.trans_le hA₁
  let c : ℝ := Real.log (A : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; linarith [Real.log_nonneg hA₁]
  let q := ENNReal.ofReal (Real.exp (-1))
  have hq : q < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simpa only [← Real.exp_zero, Real.exp_lt_exp] using (show (-1 : ℝ) < 0 by norm_num)
  have hratio : ENNReal.ofReal (Real.exp (-c)) * (A : ℝ≥0∞) = q := by
    dsimp only [c, q]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hA₀]
    field_simp
  refine ⟨c, hc, fun {f C} hC hf => ?_⟩
  let S (n : ℕ) := p ⁻¹' exponentialBox a L R ((n : ℝ) + 1)
  let K (n : ℕ) := C * ENNReal.ofReal (Real.exp (-c * n))
  refine lintegral_lt_top_of_compact_image_bounds Λ hΛ μ S
    (fun n => hp.isCompact_preimage (isCompact_exponentialBox a hL hR _)) K ?_ ?_
  · refine (ENNReal.tsum_le_tsum (fun n => mul_le_mul_right (hvol n) (K n))).trans_lt ?_
    have hterm (n : ℕ) : K n * (M * (A : ℝ≥0∞) ^ n) = (C * M) * q ^ n := by
      dsimp only [K]
      rw [mul_comm (-c) (n : ℝ), Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _),
        ← hratio, mul_pow]
      ac_rfl
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hM) (tsum_geometric_lt_top.mpr hq)
  · intro z hz
    obtain ⟨g, l, k, x, hg, hl, hk, hp', hv⟩ := hf z hz
    let n := ⌊‖x‖⌋₊
    have hlo : (n : ℝ) ≤ ‖x‖ := Nat.floor_le (norm_nonneg _)
    have hhi : ‖x‖ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    refine ⟨n, ⟨g, ?_, hg⟩, hv.trans (mul_le_mul_right ?_ _)⟩
    · change p g ∈ exponentialBox a L R ((n : ℝ) + 1)
      rw [hp']
      exact Set.mul_mem_mul (Set.mul_mem_mul hl
        ⟨_, ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hhi, rfl⟩, rfl⟩) hk
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hlo (neg_nonpos.mpr hc.le)))

end Langlands.Global.LeftCosetSpace
