import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Global.LeftCosetPeriodizationSquareIntegrable

/-! # Weighted continuity of square-integrable periodization -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

open EisensteinConstantTerm (AmbientCosets)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (Λ Γ : Subgroup H) (hle : Λ ≤ Γ) (hΓ : IsDiscrete (Γ : Set H)) (μ : Measure H)

local notation "μΛ" => discreteQuotientMeasure Λ (hΓ.mono hle) μ
local notation "μΓ" => discreteQuotientMeasure Γ hΓ μ

/-- Weight the source quotient measure by the number of parabolic cosets in the band. -/
def periodizationBandMeasure (B : Set H) : Measure (LeftCosetSpace Λ) :=
  (μΛ).withDensity (fun q => nonnegativePeriodization Λ Γ (B.indicator fun _ => 1) q.out)

omit [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] in
private theorem complexPeriodization_leftInvariant {f : H → ℂ}
    (hInv : ∀ l ∈ Λ, ∀ x, f (l * x) = f x) (x : H) (g : Γ) :
    (∑' c : AmbientCosets Γ Λ, f ((c.out : Γ).val * (g.val * x))) =
      ∑' c : AmbientCosets Γ Λ, f ((c.out : Γ).val * x) :=
  EisensteinConstantTerm.tsum_out_mul_left hInv g.property x

include hΓ in
private theorem measurable_complexPeriodization {f : H → ℂ} (hf : Measurable f)
    (hInv : ∀ l ∈ Λ, ∀ x, f (l * x) = f x) :
    Measurable (periodization Λ Γ f) := by
  let : Countable Γ := countable_of_isDiscrete Γ hΓ
  let g (x : H) := ∑' c : AmbientCosets Γ Λ, f ((c.out : Γ).val * x)
  change Measurable (fun q : LeftCosetSpace Γ => g q.out)
  apply measurable_out_of_invariant Γ (f := g)
  · exact Measurable.tsum fun c : AmbientCosets Γ Λ => hf.comp (measurable_const_mul (c.out : Γ).val)
  · exact fun g hg x => complexPeriodization_leftInvariant Λ Γ hInv x ⟨g, hg⟩

/-- Periodization on a band decreases the weighted `L²` seminorm when the
weight counts the cosets in that band. -/
def ComplexPeriodizationBandL2Statement [μ.IsMulLeftInvariant] : Prop :=
  ∀ (B : Set H), MeasurableSet B → (∀ l ∈ Λ, ∀ x, l * x ∈ B ↔ x ∈ B) →
    (∀ x, nonnegativePeriodization Λ Γ (B.indicator fun _ => 1) x ≠ ∞) →
    ∀ f : H → ℂ, Measurable f → (∀ l ∈ Λ, ∀ x, f (l * x) = f x) →
      (∀ x ∉ B, f x = 0) →
      eLpNorm (periodization Λ Γ f) 2 μΓ ≤
        eLpNorm (fun q : LeftCosetSpace Λ => f q.out) 2 (periodizationBandMeasure Λ Γ hle hΓ μ B)

theorem complexPeriodizationBandL2 [μ.IsMulLeftInvariant] :
    ComplexPeriodizationBandL2Statement Λ Γ hle hΓ μ := by
  classical
  intro B hB hBInv hCount f hf hInv hSupp
  let w (x : H) := nonnegativePeriodization Λ Γ (B.indicator fun _ => 1) x
  have hw : Measurable w := measurable_nonnegativePeriodization Λ Γ hΓ (measurable_const.indicator hB)
  have hWinv (g : H) (hg : g ∈ Λ) (x : H) : w (g * x) = w x := by
    apply nonnegativePeriodization_mul_left Λ Γ (f := B.indicator fun _ => 1) _
      (⟨g, hle hg⟩ : Γ)
    intro l hl z
    simp only [Set.indicator]
    rw [if_congr (hBInv l hl z) rfl rfl]
  have hwQ := measurable_out_of_invariant Λ hw hWinv
  have hfQ := measurable_out_of_invariant Λ hf hInv
  have hP := measurable_complexPeriodization Λ Γ hΓ hf hInv
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hP.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hfQ.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  change (∫⁻ q, ‖periodization Λ Γ f q‖ₑ ^ 2 ∂μΓ) ^ (1 / 2 : ℝ) ≤
    (∫⁻ q : LeftCosetSpace Λ, ‖f q.out‖ₑ ^ 2 ∂(μΛ).withDensity (fun q => w q.out)) ^ (1 / 2 : ℝ)
  rw [lintegral_withDensity_eq_lintegral_mul _ hwQ (hfQ.enorm.pow_const 2)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  simp only [ENNReal.rpow_two, Pi.mul_apply]
  have hBound := periodizationSquareIntegralBound Λ Γ hle hΓ μ hB hBInv hf hInv hSupp hCount
  unfold PeriodizationSquareIntegralBound at hBound
  change (∫⁻ q, ‖periodization Λ Γ f q‖ₑ ^ 2 ∂μΓ) ≤
    ∫⁻ q : LeftCosetSpace Λ, w q.out * ‖f q.out‖ₑ ^ 2 ∂μΛ
  apply le_trans _ hBound
  refine lintegral_mono fun q => pow_le_pow_left' ?_ 2
  exact enorm_tsum_le_tsum_enorm

omit [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] in
private theorem summable_of_band {B : Set H} {f : H → ℂ}
    (hSupp : ∀ x ∉ B, f x = 0)
    {x : H} (hCount : nonnegativePeriodization Λ Γ (B.indicator fun _ => 1) x ≠ ∞) :
    Summable (fun c : AmbientCosets Γ Λ => f ((c.out : Γ).val * x)) := by
  classical
  let s := {c : AmbientCosets Γ Λ | (c.out : Γ).val * x ∈ B}
  have hs : (∑' c, s.indicator (fun _ => (1 : ℝ≥0∞)) c) ≠ ∞ := by
    change (∑' c : AmbientCosets Γ Λ, (B.indicator fun _ => (1 : ℝ≥0∞)) ((c.out : Γ).val * x)) ≠ ∞
    exact hCount
  rw [← tsum_subtype, ENNReal.tsum_set_one] at hs
  let hf : s.Finite := encard_ne_top_iff.mp fun h => hs (by simp [h])
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun c hc => hSupp _ ?_
  exact fun h => hc (hf.mem_toFinset.mpr h)

/-- Differences of band-supported summands control differences of their
periodizations in `L²` with the same band-count weight. -/
theorem eLpNorm_complexPeriodization_sub_le [μ.IsMulLeftInvariant] {B : Set H}
    (hB : MeasurableSet B) (hBInv : ∀ l ∈ Λ, ∀ x, l * x ∈ B ↔ x ∈ B)
    (hCount : ∀ x, nonnegativePeriodization Λ Γ (B.indicator fun _ => 1) x ≠ ∞)
    {f g : H → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfInv : ∀ l ∈ Λ, ∀ x, f (l * x) = f x) (hgInv : ∀ l ∈ Λ, ∀ x, g (l * x) = g x)
    (hfSupp : ∀ x ∉ B, f x = 0) (hgSupp : ∀ x ∉ B, g x = 0) :
    eLpNorm (periodization Λ Γ f - periodization Λ Γ g) 2 μΓ ≤
      eLpNorm (fun q : LeftCosetSpace Λ => f q.out - g q.out) 2
        (periodizationBandMeasure Λ Γ hle hΓ μ B) := by
  have hsub : periodization Λ Γ (f - g) =
      periodization Λ Γ f - periodization Λ Γ g := by
    funext q
    exact (summable_of_band Λ Γ hfSupp (hCount q.out)).tsum_sub
      (summable_of_band Λ Γ hgSupp (hCount q.out))
  rw [← hsub]
  exact complexPeriodizationBandL2 Λ Γ hle hΓ μ B hB hBInv hCount (f - g) (hf.sub hg)
    (fun l hl x => by simp only [Pi.sub_apply, hfInv l hl x, hgInv l hl x])
    (fun x hx => by simp only [Pi.sub_apply, hfSupp x hx, hgSupp x hx, sub_self])

end Langlands.Global.LeftCosetSpace
