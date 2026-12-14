import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The volume of a box along a polar graph -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Set Metric
open scoped ENNReal NNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [AddCommGroup Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The two simultaneous real constraints in the polar graph integral. -/
def polarGraphBox (T : E →ₗ[ℝ] E) (R : ℝ) : Set E := {x | ‖x‖ ≤ R ∧ ‖T x‖ ≤ R}

theorem measurableSet_polarGraphBox (T : E →ₗ[ℝ] E) (R : ℝ) :
    MeasurableSet (polarGraphBox T R) :=
  (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le T.continuous_of_finiteDimensional.measurable.norm measurable_const)

theorem measure_smul_prod_box (μ : Measure (E × Y)) [μ.IsAddHaarMeasure]
    (S : Set E) (K : Set Y) {a : ℝ} (ha : 0 ≤ a) :
    μ ((a • S) ×ˢ K) = ENNReal.ofReal (a ^ finrank ℝ E) * μ (S ×ˢ K) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let ν := (Measure.addHaar : Measure E).prod (Measure.addHaar : Measure Y)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ = c • ν := ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  rw [hc, Measure.smul_apply, Measure.smul_apply]
  simp only [ν, Measure.prod_prod, Measure.addHaar_smul_of_nonneg _ ha,
    ENNReal.smul_def, smul_eq_mul]
  ac_rfl

/-- If the finite constraint and the two real constraints at radius `H`
exclude nonzero lattice points, a box at radius `H/2` injects into the quotient.
Real dilation then bounds all other radii. -/
theorem measure_polarGraphBox_le (μ : Measure (E × Y)) [μ.IsAddHaarMeasure]
    (Γ : AddSubgroup (E × Y)) [Countable Γ] {s : Set (E × Y)}
    (hs : IsAddFundamentalDomain Γ s μ) (hvol : μ s = 1)
    (T : E →ₗ[ℝ] E) (K : AddSubgroup Y) (hK : MeasurableSet (K : Set Y))
    {H R : ℝ} (hH : 0 < H) (hR : 0 < R)
    (hgap : ∀ γ ∈ Γ, γ.2 ∈ K → ‖γ.1‖ ≤ H → ‖T γ.1‖ ≤ H → γ = 0) :
    μ (polarGraphBox T R ×ˢ (K : Set Y)) ≤ ENNReal.ofReal ((2 * R / H) ^ finrank ℝ E) := by
  have hsmall : μ (polarGraphBox T (H / 2) ×ˢ (K : Set Y)) ≤ 1 := by
    by_contra! h
    rw [← hvol] at h
    obtain ⟨x, hx, y, hy, γ, hγ, he⟩ := hs.exists_ne_zero_vadd_eq
      (((measurableSet_polarGraphBox T _).prod hK).nullMeasurableSet) h
    apply hγ
    apply Subtype.ext
    have he' : (γ : E × Y) = y - x := eq_sub_of_add_eq he
    rw [he']
    apply hgap _ (he' ▸ γ.property) (K.sub_mem hy.2 hx.2)
    · exact (norm_sub_le y.1 x.1).trans (by linarith [hy.1.1, hx.1.1])
    · rw [Prod.fst_sub, map_sub]
      exact (norm_sub_le (T y.1) (T x.1)).trans (by linarith [hy.1.2, hx.1.2])
  let a := 2 * R / H
  have ha : 0 < a := by unfold a; positivity
  have hsub : polarGraphBox T R ⊆ a • polarGraphBox T (H / 2) := by
    intro x hx
    refine ⟨a⁻¹ • x, ⟨?_, ?_⟩, smul_inv_smul₀ ha.ne' x⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_le_iff₀ ha]
      exact hx.1.trans_eq (by unfold a; field_simp)
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_le_iff₀ ha]
      exact hx.2.trans_eq (by unfold a; field_simp)
  refine (measure_mono (Set.prod_mono hsub (Subset.rfl : (K : Set Y) ⊆ K))).trans ?_
  rw [measure_smul_prod_box μ _ _ ha.le]
  exact mul_le_of_le_one_right' hsmall

/-- Summing the volume estimate against decay of order one higher than the
real dimension gives the inverse power of the exclusion radius. -/
theorem integral_le_of_polarGraphBox (μ : Measure (E × Y)) [μ.IsAddHaarMeasure]
    (Γ : AddSubgroup (E × Y)) [Countable Γ] {s : Set (E × Y)}
    (hs : IsAddFundamentalDomain Γ s μ) (hvol : μ s = 1)
    (T : E →ₗ[ℝ] E) (K : AddSubgroup Y) (hK : MeasurableSet (K : Set Y))
    {H C : ℝ} (hH : 0 < H) (hC : 0 ≤ C)
    (hgap : ∀ γ ∈ Γ, γ.2 ∈ K → ‖γ.1‖ ≤ H → ‖T γ.1‖ ≤ H → γ = 0)
    (f : E × Y → ℝ) (hf : Integrable f μ) (hf₀ : ∀ z, 0 ≤ f z)
    (hfin : ∀ z, z.2 ∉ K → f z = 0)
    (hdec : ∀ z, f z * max 1 (max ‖z.1‖ ‖T z.1‖) ^ (finrank ℝ E + 1) ≤ C) :
    (∫ z, f z ∂μ) ≤ 2 * C * (4 / H) ^ finrank ℝ E := by
  let d := finrank ℝ E
  let S := fun k : ℕ => polarGraphBox T (2 ^ (k + 1)) ×ˢ (K : Set Y)
  let g := fun k : ℕ => (S k).indicator (fun _ => ENNReal.ofReal (C / (2 ^ k) ^ (d + 1)))
  have hg (k : ℕ) : Measurable (g k) :=
    measurable_const.indicator ((measurableSet_polarGraphBox T _).prod hK)
  have hmaj (z : E × Y) : ENNReal.ofReal (f z) ≤ ∑' k, g k z := by
    by_cases hz : z.2 ∈ K
    · obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near (le_max_left 1 (max ‖z.1‖ ‖T z.1‖))
        (show (1 : ℝ) < 2 by norm_num)
      have hz' : z ∈ S k := ⟨⟨le_of_lt (max_lt_iff.mp (max_lt_iff.mp hhi).2).1,
        le_of_lt (max_lt_iff.mp (max_lt_iff.mp hhi).2).2⟩, hz⟩
      refine le_trans ?_ (ENNReal.le_tsum k)
      unfold g
      rw [Set.indicator_of_mem hz']
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo _)
        (hf₀ z)) (hdec z)
    · simp [hfin z hz]
  let D := C * (4 / H) ^ d
  have hsum : HasSum (fun k : ℕ => D * (1 / 2 : ℝ) ^ k) (2 * C * (4 / H) ^ d) := by
    have h := (hasSum_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (by norm_num)).mul_left D
    convert h using 1
    unfold D
    ring
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf₀)]
  refine (lintegral_mono hmaj).trans ?_
  rw [lintegral_tsum (fun k => (hg k).aemeasurable), ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => by unfold D; positivity) hsum.summable]
  refine ENNReal.tsum_le_tsum fun k => ?_
  unfold g
  rw [lintegral_indicator_const ((measurableSet_polarGraphBox T _).prod hK)]
  refine (mul_le_mul_right (measure_polarGraphBox_le μ Γ hs hvol T K hK hH
    (by positivity) hgap) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change C / (2 ^ k) ^ (d + 1) * (2 * 2 ^ (k + 1) / H) ^ d = D * (1 / 2) ^ k
  unfold D
  rw [pow_succ, pow_succ, div_pow, mul_pow, mul_pow, div_pow, div_pow]
  field_simp
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring

end Langlands.Global.WeilSiegel
