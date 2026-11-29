import Langlands.Analysis.Local.HaarInversionDensityProof
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Quotient averaging for modular-equivariant nonnegative functions -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (P : Subgroup G) [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  (μG : Measure G) [μG.IsHaarMeasure] (μP : Measure P) [μP.IsHaarMeasure]

/-- Integration of a nonnegative modular-equivariant function against a fiber
normalizing weight does not depend on the weight. -/
theorem lintegral_mul_eq_of_modularEquivariance
    {φ ρ₁ ρ₂ : G → ℝ≥0∞} (hφ : Measurable φ)
    (hMod : ∀ (p : P) (g : G), φ (p.val * g) = (modularCharacter p : ℝ≥0∞) * φ g)
    (h₁ : IsNormalizingFunction P μP.inv ρ₁) (h₂ : IsNormalizingFunction P μP.inv ρ₂) :
    ∫⁻ g, ρ₁ g * φ g ∂μG = ∫⁻ g, ρ₂ g * φ g ∂μG := by
  let : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology ↥(P : Set G))
  let δ : P → ℝ≥0∞ := fun p => modularCharacter p
  have hδ : Measurable δ :=
    (ENNReal.continuous_coe.comp Langlands.Haar.continuous_modularCharacter_of_locallyCompact).measurable
  have hμP := (Langlands.Haar.haarInversionDensity P μP).1
  have hInvNorm (g : G) : (∫⁻ p : P, ρ₁ ((p⁻¹ : P).val * g) * δ p⁻¹ ∂μP.inv) = 1 := by
    have hm : Measurable fun p : P => ρ₁ ((p⁻¹ : P).val * g) * δ p⁻¹ :=
      (h₁.measurable.comp ((continuous_subtype_val.comp continuous_inv).mul_const g).measurable).mul
        (hδ.comp measurable_inv)
    rw [Measure.inv_def, lintegral_map hm measurable_inv]
    simp only [inv_inv]
    have hρg : Measurable fun p : P => ρ₁ (p.val * g) :=
      h₁.measurable.comp (continuous_subtype_val.mul_const g).measurable
    calc
      _ = ∫⁻ p : P, ρ₁ (p.val * g) ∂μP.withDensity δ := by
        rw [lintegral_withDensity_eq_lintegral_mul μP hδ hρg]
        exact lintegral_congr fun _ => mul_comm _ _
      _ = 1 := by rw [show μP.withDensity δ = μP.inv from hμP.symm]; exact h₁.lintegral_eq_one g
  have hFirst : Measurable fun z : G × P => ρ₂ (z.2.val * z.1) * (ρ₁ z.1 * φ z.1) :=
    (h₂.measurable.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst).measurable).mul
      ((h₁.measurable.mul hφ).comp measurable_fst)
  have hSecond : Measurable fun z : P × G =>
      (ρ₁ ((z.1⁻¹ : P).val * z.2) * δ z.1⁻¹) * (ρ₂ z.2 * φ z.2) :=
    ((h₁.measurable.comp (((continuous_subtype_val.comp continuous_inv).comp
      continuous_fst).mul continuous_snd).measurable).mul
      (hδ.comp (measurable_inv.comp measurable_fst))).mul
      ((h₂.measurable.mul hφ).comp measurable_snd)
  calc
    _ = ∫⁻ g, ∫⁻ p : P, ρ₂ (p.val * g) * (ρ₁ g * φ g) ∂μP.inv ∂μG := by
      apply lintegral_congr
      intro g
      have hm : Measurable fun p : P => ρ₂ (p.val * g) :=
        h₂.measurable.comp (continuous_subtype_val.mul_const g).measurable
      rw [lintegral_mul_const _ hm, h₂.lintegral_eq_one, one_mul]
    _ = ∫⁻ p : P, ∫⁻ g, ρ₂ (p.val * g) * (ρ₁ g * φ g) ∂μG ∂μP.inv :=
      lintegral_lintegral_swap hFirst.aemeasurable
    _ = ∫⁻ p : P, ∫⁻ g,
        (ρ₁ ((p⁻¹ : P).val * g) * δ p⁻¹) * (ρ₂ g * φ g) ∂μG ∂μP.inv := by
      refine lintegral_congr fun p => ?_
      rw [← lintegral_mul_left_eq_self (fun g => ρ₂ (p.val * g) * (ρ₁ g * φ g))
        ((p⁻¹ : P).val)]
      apply lintegral_congr
      intro g
      rw [← mul_assoc p.val ((p⁻¹ : P).val) g, ← Subgroup.coe_mul, mul_inv_cancel,
        Subgroup.coe_one, one_mul, hMod p⁻¹ g]
      simp only [δ]
      ac_rfl
    _ = ∫⁻ g, ∫⁻ p : P,
        (ρ₁ ((p⁻¹ : P).val * g) * δ p⁻¹) * (ρ₂ g * φ g) ∂μP.inv ∂μG :=
      lintegral_lintegral_swap hSecond.aemeasurable
    _ = _ := by
      refine lintegral_congr fun g => ?_
      have hm : Measurable fun p : P => ρ₁ ((p⁻¹ : P).val * g) * δ p⁻¹ :=
        (h₁.measurable.comp ((continuous_subtype_val.comp continuous_inv).mul_const g).measurable).mul
          (hδ.comp measurable_inv)
      rw [lintegral_mul_const _ hm, hInvNorm, one_mul]

/-- The normalized integral of a modular-equivariant function is invariant
under ambient right translation for a two-sided Haar measure. -/
theorem lintegral_modularEquivariant_mul_right [μG.IsMulRightInvariant]
    {φ ρ : G → ℝ≥0∞} (hφ : Measurable φ)
    (hMod : ∀ (p : P) (g : G), φ (p.val * g) = (modularCharacter p : ℝ≥0∞) * φ g)
    (hρ : IsNormalizingFunction P μP.inv ρ) (k : G) :
    ∫⁻ g, ρ g * φ (g * k) ∂μG = ∫⁻ g, ρ g * φ g ∂μG := by
  let ρ' : G → ℝ≥0∞ := fun g => ρ (g * k⁻¹)
  have hρ' : IsNormalizingFunction P μP.inv ρ' := by
    refine ⟨hρ.measurable.comp (measurable_mul_const k⁻¹), fun g => ?_⟩
    simpa only [ρ', mul_assoc] using hρ.lintegral_eq_one (g * k⁻¹)
  calc
    _ = ∫⁻ g, ρ' (g * k) * φ (g * k) ∂μG := by
      exact lintegral_congr fun g => by simp [ρ', mul_assoc]
    _ = ∫⁻ g, ρ' g * φ g ∂μG := lintegral_mul_right_eq_self (fun g => ρ' g * φ g) k
    _ = _ := lintegral_mul_eq_of_modularEquivariance P μG μP hφ hMod hρ' hρ

/-- Modular-equivariant nonnegative functions have a right-invariant normalized
integral for every choice of right-Haar fiber normalizing weight. -/
def ModularQuotientAveragingStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (P : Subgroup G) [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
      (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
      (μP : Measure P) [μP.IsHaarMeasure] (φ ρ : G → ℝ≥0∞),
      Measurable φ →
      (∀ (p : P) (g : G), φ (p.val * g) = (modularCharacter p : ℝ≥0∞) * φ g) →
      IsNormalizingFunction P μP.inv ρ → ∀ k : G,
      ∫⁻ g, ρ g * φ (g * k) ∂μG = ∫⁻ g, ρ g * φ g ∂μG

theorem modularQuotientAveraging : ModularQuotientAveragingStatement.{u} := by
  intro G _ _ _ _ _ _ _ _ P _ _ _ μG _ _ μP _ φ ρ hφ hMod hρ k
  exact lintegral_modularEquivariant_mul_right P μG μP hφ hMod hρ k

end Langlands.QuotientIntegration
