import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne

/-!
# The shell integral of a Heisenberg root group

Let `E` and `L` be nonarchimedean local fields whose residue cardinalities satisfy
`q_E = q_L²`, as for an unramified quadratic extension `E` of `L`. For `k ≥ 0` let
`S_k = {(x, t) ∈ E × L : 2 ord x ≥ -k, ord t ≥ -k}` (`HeisenbergShell.level`). If a function
`Ψ` on `E × L` takes the value `w^m`, `w = q_L⁻² z`, on `S_m ∖ S_{m-1}` (and `1` on `S_0`),
and `|z| < 1`, then `Ψ` is integrable for the product `μ_E × μ_L` of the Haar measures giving
the valuation rings volume one, with integral
`(1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²)` (`HeisenbergShell.integral_eq`).

This is the integral of Casselman, *The unramified principal series of p-adic groups I. The
spherical function*, Compositio Math. 40 (1980), §3, for a multipliable root: the root group of
the unitary group in three variables is parametrized by `E × L`, and the spherical function at
`s⁻¹ u` depends only on the level of `u`. The proof writes `Ψ = Σ_k (w^k - w^{k+1}) 1_{S_k}`,
integrates term by term (`μ(S_k) = q_L^{2⌊k/2⌋ + k}`) and sums the even and odd terms
separately.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

namespace HeisenbergShell

open GeneralLinear.PositiveSpherical (residueUnit)

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

variable (E L) in
/-- The level set `S_k = {(x, t) : ord x ≥ -⌊k/2⌋, ord t ≥ -k}`, that is `2 ord x ≥ -k` and
`ord t ≥ -k`. -/
def level (k : ℕ) : Set (E × L) :=
  {p | ((-((k / 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ FML.ord E p.1 ∧
    ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ FML.ord L p.2}

theorem mem_level (k : ℕ) (p : E × L) :
    p ∈ level E L k ↔ ((-((k / 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ FML.ord E p.1 ∧
      ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ FML.ord L p.2 := Iff.rfl

theorem level_mono {k k' : ℕ} (h : k ≤ k') : level E L k ⊆ level E L k' := by
  rintro p ⟨h1, h2⟩
  have hd : k / 2 ≤ k' / 2 := Nat.div_le_div_right h
  refine ⟨le_trans ?_ h1, le_trans ?_ h2⟩
  · rw [WithTop.coe_le_coe]
    omega
  · rw [WithTop.coe_le_coe]
    omega

/-- Every element has order bounded below by some `-N`. -/
theorem exists_neg_le_ord (x : E) : ∃ N : ℕ, ((-(N : ℤ) : ℤ) : WithTop ℤ) ≤ FML.ord E x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff E).mpr hx)
  refine ⟨e.natAbs, ?_⟩
  rw [← he, WithTop.coe_le_coe]
  omega

theorem exists_mem_level (p : E × L) : ∃ k, p ∈ level E L k := by
  obtain ⟨N1, h1⟩ := exists_neg_le_ord p.1
  obtain ⟨N2, h2⟩ := exists_neg_le_ord p.2
  refine ⟨2 * (N1 + N2), le_trans ?_ h1, le_trans ?_ h2⟩
  · rw [WithTop.coe_le_coe]
    omega
  · rw [WithTop.coe_le_coe]
    omega

/-- The uniformizer as a unit. -/
abbrev uniformizerUnit (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Fˣ :=
  Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

theorem level_eq (k : ℕ) :
    level E L k =
      ((fun c : E => ((uniformizerUnit E : Eˣ) : E) ^ (k / 2) * c) ⁻¹'
          ((ValuativeRel.valuation E).integer : Set E)) ×ˢ
        ((fun c : L => ((uniformizerUnit L : Lˣ) : L) ^ k * c) ⁻¹'
          ((ValuativeRel.valuation L).integer : Set L)) := by
  ext p
  rw [Set.mem_prod, KazhdanPatterson.mem_preimage_pow_mul_integer_iff
      (LocalField.ord_uniformizer E),
    KazhdanPatterson.mem_preimage_pow_mul_integer_iff (LocalField.ord_uniformizer L)]
  rfl

theorem measurableSet_level [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L]
    [BorelSpace L] (k : ℕ) : MeasurableSet (level E L k) := by
  rw [level_eq]
  exact ((Valuation.isOpen_integer (v := ValuativeRel.valuation E)).measurableSet.preimage
      (continuous_const.mul continuous_id).measurable).prod
    ((Valuation.isOpen_integer (v := ValuativeRel.valuation L)).measurableSet.preimage
      (continuous_const.mul continuous_id).measurable)

/-- `μ(S_k) = q_E^{⌊k/2⌋} q_L^k`. -/
theorem measure_level [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L]
    (μE : Measure E) [μE.IsAddHaarMeasure] (μL : Measure L) [μL.IsAddHaarMeasure] [SFinite μL]
    (hμE : μE ((ValuativeRel.valuation E).integer : Set E) = 1)
    (hμL : μL ((ValuativeRel.valuation L).integer : Set L) = 1) (k : ℕ) :
    (μE.prod μL) (level E L k) =
      ((residueUnit E : ℝ≥0) : ℝ≥0∞) ^ (k / 2) * ((residueUnit L : ℝ≥0) : ℝ≥0∞) ^ k := by
  rw [level_eq, Measure.prod_prod,
    KazhdanPatterson.measure_preimage_pow_mul_integer (LocalField.ord_uniformizer E),
    KazhdanPatterson.measure_preimage_pow_mul_integer (LocalField.ord_uniformizer L), hμE, hμL,
    mul_one, mul_one]

/-- **The shell integral.** If `q_E = q_L²`, `|z| < 1` and `Ψ` takes the value `w^m`,
`w = q_L⁻² z`, at every point whose smallest level is `m`, then `Ψ` is integrable for
`μ_E × μ_L` (the Haar measures giving the valuation rings volume one) and its integral is
`(1 - q_L⁻² z)(1 + q_L⁻¹ z)/(1 - z²)`. -/
theorem integral_eq [MeasurableSpace E] [BorelSpace E] [MeasurableSpace L] [BorelSpace L]
    (μE : Measure E) [μE.IsAddHaarMeasure] (μL : Measure L) [μL.IsAddHaarMeasure] [SFinite μL]
    (hμE : μE ((ValuativeRel.valuation E).integer : Set E) = 1)
    (hμL : μL ((ValuativeRel.valuation L).integer : Set L) = 1)
    (hq : LocalField.residueCardinality E = LocalField.residueCardinality L ^ 2)
    (z : ℂ) (hz : ‖z‖ < 1) (Ψ : E × L → ℂ)
    (hΨ : ∀ (m : ℕ) (p : E × L), p ∈ level E L m → (∀ k < m, p ∉ level E L k) →
      Ψ p = (((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ * z) ^ m) :
    Integrable Ψ (μE.prod μL) ∧
      ∫ p, Ψ p ∂(μE.prod μL) =
        (1 - ((LocalField.residueCardinality L : ℂ) ^ 2)⁻¹ * z) *
          (1 + (LocalField.residueCardinality L : ℂ)⁻¹ * z) / (1 - z ^ 2) := by
  classical
  set μ : Measure (E × L) := μE.prod μL with hμdef
  set q : ℕ := LocalField.residueCardinality L with hqdef
  have hq1 : 1 < q := LocalField.residueCardinality_gt_one L
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq1
  have hqR0 : (0 : ℝ) < q := lt_trans zero_lt_one hqR
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqnorm : ‖(q : ℂ)‖ = (q : ℝ) := by simp
  set w : ℂ := ((q : ℂ) ^ 2)⁻¹ * z with hwdef
  have hQw : (q : ℂ) ^ 2 * w = z := by
    rw [hwdef, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hqC), one_mul]
  have hwQ : ‖w‖ * (q : ℝ) ^ 2 = ‖z‖ := by
    have h := congrArg norm hQw
    rw [norm_mul, norm_pow, hqnorm] at h
    rw [← h, mul_comm]
  have hw : ‖w‖ < 1 := by
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hqR.le
    by_contra h
    push Not at h
    have : (1 : ℝ) ≤ ‖w‖ * (q : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le h h2
    rw [hwQ] at this
    exact absurd hz (not_lt.mpr this)
  have hne_of_norm : ∀ a : ℂ, ‖a‖ < 1 → (1 : ℂ) - a ≠ 0 := fun a ha h => by
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at ha
    exact lt_irrefl _ ha
  have h1w : (1 : ℂ) - w ≠ 0 := hne_of_norm w hw
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have h1z2 : (1 : ℂ) - z ^ 2 ≠ 0 := hne_of_norm _ hz2
  have hqz : ‖(q : ℂ)⁻¹ * z‖ < 1 := by
    rw [norm_mul, norm_inv, hqnorm]
    calc (q : ℝ)⁻¹ * ‖z‖ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hqR.le) (norm_nonneg z)
      _ < 1 := by rw [one_mul]; exact hz
  have h1qz : (1 : ℂ) + (q : ℂ)⁻¹ * z ≠ 0 := by
    have := hne_of_norm (-((q : ℂ)⁻¹ * z)) (by rw [norm_neg]; exact hqz)
    rwa [sub_neg_eq_add] at this
  -- the volumes of the levels
  have hfin : ∀ k, μ (level E L k) ≠ ⊤ := fun k => by
    rw [hμdef, measure_level μE μL hμE hμL]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hreal : ∀ k, μ.real (level E L k) = (q : ℝ) ^ (2 * (k / 2) + k) := fun k => by
    rw [measureReal_def, hμdef, measure_level μE μL hμE hμL, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
      GeneralLinear.PositiveSpherical.residueUnit_val,
      GeneralLinear.PositiveSpherical.residueUnit_val, hq]
    push_cast
    rw [pow_add, pow_mul]
  -- the decomposition `Ψ = Σ_k (w^k - w^{k+1}) 1_{S_k}`
  let f : ℕ → E × L → ℂ := fun k => (level E L k).indicator fun _ => w ^ k - w ^ (k + 1)
  have hpt : ∀ p, Ψ p = ∑' k, f k p := by
    intro p
    have hex := exists_mem_level (E := E) (L := L) p
    have hm : p ∈ level E L (Nat.find hex) := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex, p ∉ level E L k := fun k hk => Nat.find_min hex hk
    rw [hΨ _ p hm hmin]
    symm
    apply HasSum.tsum_eq
    rw [← hasSum_nat_add_iff' (Nat.find hex)]
    have h0 : ∑ i ∈ Finset.range (Nat.find hex), f i p = 0 :=
      Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hmin i (Finset.mem_range.mp hi)) _
    rw [h0, sub_zero]
    have hfun : (fun n => f (n + Nat.find hex) p) =
        fun n => (w ^ Nat.find hex * (1 - w)) * w ^ n := by
      funext n
      change (level E L (n + Nat.find hex)).indicator _ p = _
      rw [Set.indicator_of_mem (level_mono (Nat.le_add_left _ n) hm)]
      ring
    rw [hfun]
    convert (hasSum_geometric_of_norm_lt_one hw).mul_left (w ^ Nat.find hex * (1 - w)) using 1
    rw [mul_assoc, mul_inv_cancel₀ h1w, mul_one]
  -- term-by-term integration
  have hint : ∀ k, Integrable (f k) μ := fun k =>
    (integrable_indicator_iff (measurableSet_level k)).mpr (integrableOn_const (hfin k))
  have hval : ∀ k, ∫ p, f k p ∂μ = ((q : ℂ) ^ (2 * (k / 2) + k)) * (w ^ k - w ^ (k + 1)) :=
    fun k => by
      change ∫ p, (level E L k).indicator (fun _ => w ^ k - w ^ (k + 1)) p ∂μ = _
      rw [integral_indicator_const _ (measurableSet_level k), hreal, Complex.real_smul]
      push_cast
      rfl
  have hnorm : ∀ k, ∫ p, ‖f k p‖ ∂μ ≤ ‖1 - w‖ * ‖z‖ ^ k := fun k => by
    change ∫ p, ‖(level E L k).indicator (fun _ => w ^ k - w ^ (k + 1)) p‖ ∂μ ≤ _
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator_const _ (measurableSet_level k), hreal, smul_eq_mul,
      show w ^ k - w ^ (k + 1) = w ^ k * (1 - w) by ring, norm_mul, norm_pow, ← hwQ, mul_pow,
      ← pow_mul]
    have hle : (q : ℝ) ^ (2 * (k / 2) + k) ≤ (q : ℝ) ^ (2 * k) :=
      pow_le_pow_right₀ hqR.le (by omega)
    have h0 : 0 ≤ ‖w‖ ^ k * ‖1 - w‖ := mul_nonneg (pow_nonneg (norm_nonneg w) k) (norm_nonneg _)
    calc (q : ℝ) ^ (2 * (k / 2) + k) * (‖w‖ ^ k * ‖1 - w‖)
        ≤ (q : ℝ) ^ (2 * k) * (‖w‖ ^ k * ‖1 - w‖) := mul_le_mul_of_nonneg_right hle h0
      _ = ‖1 - w‖ * (‖w‖ ^ k * (q : ℝ) ^ (2 * k)) := by ring
  have hsum : Summable fun k => ∫ p, ‖f k p‖ ∂μ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hnorm
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖1 - w‖)
  -- the even and odd terms
  have heven : ∀ j, ∫ p, f (2 * j) p ∂μ = (1 - w) * (z ^ 2) ^ j := fun j => by
    rw [hval, show 2 * (2 * j / 2) + 2 * j = 2 * (2 * j) by omega, pow_mul, ← hQw]
    ring
  have hodd : ∀ j, ∫ p, f (2 * j + 1) p ∂μ = (1 - w) * ((q : ℂ)⁻¹ * z) * (z ^ 2) ^ j :=
    fun j => by
      rw [hval, show 2 * ((2 * j + 1) / 2) + (2 * j + 1) = 4 * j + 1 by omega, ← hQw]
      field_simp
      ring
  have hgeo := hasSum_geometric_of_norm_lt_one hz2
  have hI : ∫ p, Ψ p ∂μ = (1 - w) * (1 + (q : ℂ)⁻¹ * z) / (1 - z ^ 2) := by
    calc ∫ p, Ψ p ∂μ = ∫ p, ∑' k, f k p ∂μ := integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∑' k, ∫ p, f k p ∂μ := (integral_tsum_of_summable_integral_norm hint hsum).symm
      _ = (∑' j, ∫ p, f (2 * j) p ∂μ) + ∑' j, ∫ p, f (2 * j + 1) p ∂μ := by
          refine (tsum_even_add_odd ?_ ?_).symm
          · exact (hgeo.mul_left (1 - w)).summable.congr fun j => (heven j).symm
          · exact (hgeo.mul_left _).summable.congr fun j => (hodd j).symm
      _ = (1 - w) * (1 - z ^ 2)⁻¹ + (1 - w) * ((q : ℂ)⁻¹ * z) * (1 - z ^ 2)⁻¹ := by
          simp_rw [heven, hodd]
          rw [(hgeo.mul_left _).tsum_eq, (hgeo.mul_left _).tsum_eq]
      _ = _ := by
          field_simp
  refine ⟨Integrable.of_integral_ne_zero ?_, hI⟩
  rw [hI]
  exact div_ne_zero (mul_ne_zero h1w h1qz) h1z2

end HeisenbergShell

end Langlands.BaseChange.Unitary
