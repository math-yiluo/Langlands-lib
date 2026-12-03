import Langlands.Global.EisensteinConstantTerm.QuotientUnfolding
import Langlands.Global.EisensteinConstantTerm.Bruhat

/-! # Periodization between two discrete quotients -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

open EisensteinConstantTerm (AmbientCosets)

variable {H : Type*} [Group H]

/-- Sum a function over the cosets of `Λ` in `Γ`, evaluated at the chosen
representative of a point of `Γ \ H`. -/
def periodization (Λ Γ : Subgroup H) (f : H → ℂ) (q : LeftCosetSpace Γ) : ℂ :=
  ∑' c : AmbientCosets Γ Λ, f ((c.out : Γ).val * q.out)

variable [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]

/-- If a left `Λ`-invariant function is integrable on `Λ \ H`, its
periodization on `Γ \ H` is integrable and has the same integral, with
both quotient measures obtained from the same left invariant measure. -/
theorem integral_periodization_eq (Λ Γ : Subgroup H) (hle : Λ ≤ Γ)
    (hΓ : IsDiscrete (Γ : Set H)) (μ : Measure H) [μ.IsMulLeftInvariant]
    {f : H → ℂ} (hf : Measurable f) (hinv : ∀ l ∈ Λ, ∀ x, f (l * x) = f x)
    (hInt : Integrable (fun q : LeftCosetSpace Λ => f q.out)
      (discreteQuotientMeasure Λ (hΓ.mono hle) μ)) :
    Integrable (periodization Λ Γ f) (discreteQuotientMeasure Γ hΓ μ) ∧
      ∫ q, periodization Λ Γ f q ∂discreteQuotientMeasure Γ hΓ μ =
        ∫ q : LeftCosetSpace Λ, f q.out ∂discreteQuotientMeasure Λ (hΓ.mono hle) μ := by
  let T := fundamentalDomain Γ hΓ
  let ρ (c : AmbientCosets Γ Λ) : H := (c.out : Γ).val
  let S := ⋃ c, ρ c • T
  let op (x : H) := ∑' c, f (ρ c * x)
  let : Countable Γ := countable_of_isDiscrete Γ hΓ
  let : Countable Λ := countable_of_isDiscrete Λ (hΓ.mono hle)
  have hT : MeasurableSet T := measurableSet_fundamentalDomain Γ hΓ
  have hT' := fundamentalDomain_unique Γ hΓ
  have hρ_mem (c : AmbientCosets Γ Λ) : ρ c ∈ Γ := c.out.property
  have hρ : ∀ x ∈ Γ, ∃! c, x * (ρ c)⁻¹ ∈ Λ :=
    RankinSelbergGlobal.Unfolding.existsUnique_cosetRep Λ Γ
  have hS : IsFundamentalDomain Λ S μ :=
    EisensteinConstantTerm.isFundamentalDomain_iUnion_smul hle hT hT' ρ hρ_mem hρ μ
  have hμ : discreteQuotientMeasure Λ (hΓ.mono hle) μ = quotientMeasure Λ μ S :=
    discreteQuotientMeasure_eq Λ (hΓ.mono hle) μ hS
  have hInv (l : Λ) (x : H) : f (l.val * x) = f x := hinv l.val l.property x
  have hFinite : ∫⁻ v in T, ∑' c, ‖f (ρ c * v)‖ₑ ∂μ ≠ ∞ := by
    rw [← EisensteinConstantTerm.lintegral_unfold μ hT hT' ρ hρ_mem hρ hf hInv, ← hμ]
    exact (hasFiniteIntegral_iff_enorm.mp hInt.hasFiniteIntegral).ne
  obtain ⟨_, hIntΓ, hEq⟩ :=
    EisensteinConstantTerm.integral_unfold μ hT hT' ρ hρ_mem hρ hf hInv hFinite
  have hOpInv (a : Γ) (x : H) : op (a.val * x) = op x :=
    EisensteinConstantTerm.tsum_out_mul_left hinv a.property x
  have hOpMeas : Measurable op := Measurable.tsum fun c => hf.comp (measurable_const_mul (ρ c))
  have hRep : periodization Λ Γ f = lift Γ op hOpInv :=
    RankinSelbergGlobal.Unfolding.out_eq_lift Γ op hOpInv
  have hMeas : Measurable (periodization Λ Γ f) := by
    rw [hRep]
    exact measurable_from_quotient.mpr hOpMeas
  have hLift (x : H) : periodization Λ Γ f (mk Γ x) = op x := by rw [hRep]; rfl
  refine ⟨(integrable_quotientMeasure_iff Γ μ T (periodization Λ Γ f)
    hMeas.aestronglyMeasurable).2 ?_, ?_⟩
  · simpa only [hLift] using hIntΓ
  · change (∫ q, periodization Λ Γ f q ∂quotientMeasure Γ μ T) = _
    rw [integral_quotientMeasure Γ μ T (periodization Λ Γ f) hMeas.aestronglyMeasurable,
      hμ]
    simpa only [hLift] using hEq.symm

end Langlands.Global.LeftCosetSpace
