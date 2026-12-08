import Langlands.Representation.Archimedean.ComplexDominanceChart
import Langlands.Representation.Archimedean.ComplexReverseBlockRecursion

/-! # Coefficient growth along the diagonal associated to a cut -/

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Archimedean.ComplexDominance

open ComplexBlockChart ComplexBlockParabolic ComplexBlockLimit ComplexBlockLimitSum
  ComplexPartialJacquet ComplexJacquetLimit ComplexDuality ComplexKIntegralInvariance
open ComplexReverseBlockRecursion (coeff)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {a k : ℕ} {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ}

/-- A positive real diagonal entry as a complex unit. -/
def positiveUnit (s : ℝ) (hs : 0 < s) : ℂˣ :=
  Units.mk0 (s : ℂ) (by exact_mod_cast hs.ne')

/-- The normalized inverse character at `diag(1_a, s 1_{k+1})`. -/
def tailScalar (a k : ℕ) (χ : ℕ → ℂˣ → ℂ) (s : ℂˣ) : ℂ :=
  principalSeriesCharacter ℂ (a + (k + 1)) (dualChar χ) (tailEntries s)

/-- The growth power of the normalized inverse character on the positive block diagonal. -/
def tailPower (a k : ℕ) (e : ℕ → ℂ) : ℝ :=
  ∑ j : Fin (k + 1), normExponent (fun l => -e l) (a + (k + 1)) (a + j)

theorem norm_tailScalar (hχ : IsPhasePower χ e) {s : ℝ} (hs : 0 < s) :
    ‖tailScalar a k χ (positiveUnit s hs)‖ = s ^ tailPower a k e := by
  rw [tailScalar, norm_principalSeriesCharacter hχ.dual, Fin.prod_univ_add]
  have hl (l : Fin a) :
      ‖((tailEntries (positiveUnit s hs) (l.castAdd (k + 1))) : ℂ)‖ = 1 := by
    simp [tailEntries, l.isLt]
  have hr (j : Fin (k + 1)) :
      ‖((tailEntries (positiveUnit s hs) (j.natAdd a)) : ℂ)‖ = s := by
    simp [tailEntries, positiveUnit, Complex.norm_real, abs_of_pos hs]
  simp_rw [hl, hr, Fin.val_natAdd, Real.one_rpow, Finset.prod_const_one, one_mul,
    ← Real.rpow_sum_of_pos hs, tailPower, normExponent]

/-- The compact coefficient on the positive block diagonal is the normalized coefficient in the
block chart multiplied by the inverse character and the chart integration constant. -/
theorem exists_coefficient_factor (hT3 : ComplexBlockParabolicIntegrationStatement) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ}, IsPhasePower χ e →
        ∀ {u h : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ},
          u ∈ principalSeries ℂ (a + (k + 1)) (dualChar χ) →
          h ∈ principalSeries ℂ (a + (k + 1)) χ →
          ∀ {s : ℝ} (hs : 0 < s),
            coeff u h (dTail (a := a) (k := k + 1) (positiveUnit s hs)) =
              (c : ℂ) * (tailScalar a k χ (positiveUnit s hs) * tripleΦ u h s) := by
  obtain ⟨c, hc, hT3'⟩ := hT3 a (k + 1)
  refine ⟨c, hc, fun {χ e} hχ {u h} hu hh {s} hs => ?_⟩
  let d := dTail (a := a) (k := k + 1) (positiveUnit s hs)
  let F : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ := fun y => u (y * d) * h y
  have hud := rightTranslation_mem_principalSeries (χ := dualChar χ) hu d
  have hF : F ∈ principalSeries ℂ (a + (k + 1)) (modulusCharacter (a + (k + 1))) := by
    refine ⟨contMDiff_mul_fun hud.1 hh.1, fun z v y => ?_⟩
    simp only [F]
    rw [mul_assoc _ y, hu.2 z v, hh.2 z v y, ← principalSeriesCharacter_dual_mul hχ]
    ring
  have hdu (y : Langlands.GeneralLinear (a + (k + 1)) ℂ) :
      u (d * y) = tailScalar a k χ (positiveUnit s hs) * u y := by
    simpa [d, dTail, tailScalar] using hu.2 (tailEntries (positiveUnit s hs)) 1 y
  have hpt (κ₁ : unitaryCompact ℂ a) (κ₂ : unitaryCompact ℂ (k + 1))
      (X : Fin (k + 1) → Fin a → ℂ) :
      F (blockLowerGL (a := a) (k := k + 1) (Matrix.of X) *
        blockDiagGL (κ₁ : Langlands.GeneralLinear a ℂ) (κ₂ : Langlands.GeneralLinear (k + 1) ℂ)) =
        tailScalar a k χ (positiveUnit s hs) * Φ u h s κ₁ κ₂ X := by
    simp only [F, Φ]
    change u ((blockLowerGL _ * _) * dTail _) * _ = _
    rw [mul_assoc, blockDiagGL_mul_dTail, ← mul_assoc, blockLowerGL_mul_dTail, mul_assoc, hdu]
    simp only [positiveUnit, Units.val_mk0, Complex.ofReal_inv]
    ring
  have h1 := (hT3' F hF).2
  simp_rw [hpt, integral_const_mul] at h1
  exact h1

private theorem tendsto_tripleΦ_of_bound
    {u h : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hu : Continuous u) (hh : Continuous h) {D : (Fin (k + 1) → Fin a → ℂ) → ℝ}
    (hDi : Integrable D)
    (hbound : ∀ (n : ℕ) (κ₁ : unitaryCompact ℂ a) (κ₂ : unitaryCompact ℂ (k + 1))
      (X : Fin (k + 1) → Fin a → ℂ), ‖Φ u h ((n : ℝ) + 1) κ₁ κ₂ X‖ ≤ D X) :
    Tendsto (fun n : ℕ => tripleΦ u h ((n : ℝ) + 1)) atTop (𝓝 (blockTerm u h)) := by
  have hX (κ₁ : unitaryCompact ℂ a) (κ₂ : unitaryCompact ℂ (k + 1)) :
      Tendsto (fun n : ℕ => ∫ X, Φ u h ((n : ℝ) + 1) κ₁ κ₂ X) atTop
        (𝓝 (u (blockDiagGL (κ₁ : Langlands.GeneralLinear a ℂ)
            (κ₂ : Langlands.GeneralLinear (k + 1) ℂ)) *
          ∫ X : Fin (k + 1) → Fin a → ℂ, h (blockLowerGL (a := a) (k := k + 1) (Matrix.of X) *
            blockDiagGL (κ₁ : Langlands.GeneralLinear a ℂ)
              (κ₂ : Langlands.GeneralLinear (k + 1) ℂ)))) := by
    rw [← integral_const_mul]
    have hcX (n : ℕ) : Continuous fun X : Fin (k + 1) → Fin a → ℂ =>
        Φ u h ((n : ℝ) + 1) κ₁ κ₂ X :=
      continuous_Φ hu hh _ continuous_const continuous_const continuous_id
    refine tendsto_integral_of_dominated_convergence D
      (fun n => (hcX n).aestronglyMeasurable)
      hDi (fun n => ae_of_all _ (hbound n κ₁ κ₂)) (ae_of_all _ fun X => ?_)
    have hs : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • Matrix.of X) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [Function.comp_def, one_div] using this
      simpa using h1.smul_const (Matrix.of X)
    have hcont : Continuous fun Y : Matrix (Fin (k + 1)) (Fin a) ℂ =>
        u (blockLowerGL (a := a) (k := k + 1) Y *
          blockDiagGL (κ₁ : Langlands.GeneralLinear a ℂ) (κ₂ : Langlands.GeneralLinear (k + 1) ℂ)) :=
      hu.comp (continuous_blockLowerGL.mul continuous_const)
    have h2 := (hcont.tendsto 0).comp hs
    simp only [Function.comp_def, blockLowerGL_zero, one_mul] at h2
    exact h2.mul_const _
  have hK2 (κ₁ : unitaryCompact ℂ a) :
      Tendsto (fun n : ℕ => ∫ κ₂ : unitaryCompact ℂ (k + 1),
        (∫ X, Φ u h ((n : ℝ) + 1) κ₁ κ₂ X) ∂unitaryHaar (k + 1)) atTop
        (𝓝 (∫ κ₂ : unitaryCompact ℂ (k + 1), u (blockDiagGL (κ₁ : Langlands.GeneralLinear a ℂ)
            (κ₂ : Langlands.GeneralLinear (k + 1) ℂ)) *
          (∫ X : Fin (k + 1) → Fin a → ℂ, h (blockLowerGL (a := a) (k := k + 1) (Matrix.of X) *
            blockDiagGL (κ₁ : Langlands.GeneralLinear a ℂ)
              (κ₂ : Langlands.GeneralLinear (k + 1) ℂ))) ∂unitaryHaar (k + 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∫ X, D X) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun κ₂ => ?_) (ae_of_all _ fun κ₂ => hX κ₁ κ₂)
    · exact AEStronglyMeasurable.integral_prod_right'
        (f := fun q : unitaryCompact ℂ (k + 1) × (Fin (k + 1) → Fin a → ℂ) =>
          Φ u h ((n : ℝ) + 1) κ₁ q.1 q.2)
        (continuous_Φ hu hh _ continuous_const continuous_fst continuous_snd).aestronglyMeasurable
    · exact norm_integral_le_of_norm_le hDi (ae_of_all _ (hbound n κ₁ κ₂))
  refine tendsto_integral_of_dominated_convergence (fun _ => ∫ X, D X) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun κ₁ => ?_) (ae_of_all _ hK2)
  · exact AEStronglyMeasurable.integral_prod_right'
      (f := fun p : unitaryCompact ℂ a × unitaryCompact ℂ (k + 1) =>
        ∫ X, Φ u h ((n : ℝ) + 1) p.1 p.2 X)
      (AEStronglyMeasurable.integral_prod_right'
        (f := fun p : (unitaryCompact ℂ a × unitaryCompact ℂ (k + 1)) ×
          (Fin (k + 1) → Fin a → ℂ) => Φ u h ((n : ℝ) + 1) p.1.1 p.1.2 p.2)
        (continuous_Φ hu hh _ (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd).aestronglyMeasurable)
  · simpa using
      norm_integral_le_of_norm_le_const (μ := unitaryHaar (k + 1)) (C := ∫ X, D X)
        (ae_of_all _ fun κ₂ => norm_integral_le_of_norm_le hDi (ae_of_all _ (hbound n κ₁ κ₂)))

/-- The normalized coefficient converges to the leading block term at every strict cut. -/
theorem tendsto_tripleΦ_of_gap (hT1 : ComplexBlockChartIntegrableStatement)
    (hχ : IsPhasePower χ e) (hord : ∀ l < a + k, (e (l + 1)).re ≤ (e l).re)
    (hgap : ∀ l, l + 1 = a → (e (l + 1)).re < (e l).re)
    {u h : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hu : u ∈ principalSeries ℂ (a + (k + 1)) (dualChar χ))
    (hh : h ∈ principalSeries ℂ (a + (k + 1)) χ) :
    Tendsto (fun n : ℕ => tripleΦ u h ((n : ℝ) + 1)) atTop (𝓝 (blockTerm u h)) := by
  obtain ⟨Cu, hCu⟩ := exists_bound_unitaryCompact hu.1.continuous
  obtain ⟨Ch, hCh⟩ := exists_bound_unitaryCompact hh.1.continuous
  have htail := chartEnvelope_tail (a := a) e le_rfl (fun l hl => hord l (by omega))
    (fun l hl => sub_neg.mpr (hgap l hl))
  refine tendsto_tripleΦ_of_bound hu.1.continuous hh.1.continuous
    ((hT1 a (k + 1) _ htail).const_mul (Cu * Ch)) (fun n κ₁ κ₂ X => ?_)
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  simpa only [mul_zero, Real.rpow_zero, mul_one] using
    norm_Φ_le_shift hχ hord hu hh hCu hCh hn (δ := 0) le_rfl κ₁ κ₂ X

/-- At any cut, the normalized coefficient grows more slowly than a constant times the scale to
the power `2a²δ`, for each `δ > 0`. -/
theorem norm_tripleΦ_le_rpow (hT1 : ComplexBlockChartIntegrableStatement)
    (hχ : IsPhasePower χ e) (hord : ∀ l < a + k, (e (l + 1)).re ≤ (e l).re)
    {u h : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hu : u ∈ principalSeries ℂ (a + (k + 1)) (dualChar χ))
    (hh : h ∈ principalSeries ℂ (a + (k + 1)) χ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
      ‖tripleΦ u h s‖ ≤ C * s ^ (2 * (a : ℝ) * (a : ℝ) * δ) := by
  obtain ⟨Cu, hCu⟩ := exists_bound_unitaryCompact hu.1.continuous
  obtain ⟨Ch, hCh⟩ := exists_bound_unitaryCompact hh.1.continuous
  let D : (Fin (k + 1) → Fin a → ℂ) → ℝ :=
    fun X => blockChartBound (chartEnvelope e δ) (Matrix.of X)
  have hDi : Integrable D := hT1 a (k + 1) _
    (chartEnvelope_tail e hδ.le (fun l hl => hord l (by omega)) fun l hl => by
      linarith [hord l (by omega)])
  refine ⟨Cu * Ch * (∫ X, D X), fun s hs => ?_⟩
  let c := Cu * Ch * s ^ (2 * (a : ℝ) * (a : ℝ) * δ)
  have hX (κ₁ : unitaryCompact ℂ a) (κ₂ : unitaryCompact ℂ (k + 1)) :
      ‖∫ X, Φ u h s κ₁ κ₂ X‖ ≤ c * ∫ X, D X := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hDi.const_mul c)
      (ae_of_all _ (norm_Φ_le_shift hχ hord hu hh hCu hCh hs hδ.le κ₁ κ₂))
  have hK (κ₁ : unitaryCompact ℂ a) :
      ‖∫ κ₂ : unitaryCompact ℂ (k + 1),
        (∫ X, Φ u h s κ₁ κ₂ X) ∂unitaryHaar (k + 1)‖ ≤ c * ∫ X, D X := by
    simpa using norm_integral_le_of_norm_le_const (μ := unitaryHaar (k + 1))
      (ae_of_all _ (hX κ₁))
  calc
    _ ≤ c * ∫ X, D X := by
      simpa [tripleΦ] using
        norm_integral_le_of_norm_le_const (μ := unitaryHaar a) (ae_of_all _ hK)
    _ = _ := by dsimp only [c]; ring

end Langlands.Archimedean.ComplexDominance
