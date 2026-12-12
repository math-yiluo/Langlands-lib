import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Iwasawa measure on the quotient by the full Levi -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear MeasureTheory MeasureTheory.Measure QuotientIntegration TwistedVanDijk
open scoped ENNReal NNReal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (B : BlockShape r)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_locallyCompact unipotentSubgroup_secondCountable integralGL_secondCountable
  glMeasurableSpace glBorelSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local notation "G" => GeneralLinear r F
local notation "M" => B.Levi F
local notation "U" => B.unipotentSubgroup F
local notation "K" => integralGL F r

variable (H : Subgroup (GeneralLinear r F))

/-- The pushforward of the normalized radical and compact Haar measures to `H \ G`
by `(u, k) ↦ H u k`. For the full Levi it is the compatible quotient measure. -/
def radicalCompactQuotientMeasure : Measure (LeftQuotient H) :=
  ((orbitalDescentRadicalHaar (E := F) B).prod (standardCompactHaar F r)).map
    (fun p : U × K => leftQuotientMap H (p.1.val * p.2.val))

variable (e : B.Levi F ≃ₜ* H) (he : ∀ m : B.Levi F, (e m).val = B.leviEmbedding F m)

include he

set_option maxHeartbeats 1000000 in
/-- When `H` is the full Levi, the Iwasawa product measure descends to the quotient
with both the ambient and Levi Haar measures normalized at their integral subgroups. -/
theorem radicalCompactQuotientMeasure_isCompatible (hH : IsClosed (H : Set G)) :
    let μH := (orbitalDescentLeviHaar F B).map e
    let _ : μH.IsMulRightInvariant := isMulRightInvariant_map e _
    IsCompatible H (glHaar F r) μH (radicalCompactQuotientMeasure B H) := by
  let μM := orbitalDescentLeviHaar F B
  let μH := μM.map e
  let μU := orbitalDescentRadicalHaar (E := F) B
  let μK := standardCompactHaar F r
  let μG := glHaar F r
  let _ : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology H :=
    inferInstanceAs (SecondCountableTopology (H : Set G))
  let _ : μH.IsHaarMeasure := e.isHaarMeasure_map μM
  let _ : μH.IsMulRightInvariant := isMulRightInvariant_map e μM
  let _ : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F r μG
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH μG μH
  change IsCompatible H μG μH (radicalCompactQuotientMeasure B H)
  suffices ν = radicalCompactQuotientMeasure B H by rwa [← this]
  let t (p : U × K) : G := p.1.val * p.2.val
  let q (p : U × K) := leftQuotientMap H (t p)
  let mult (p : M × (U × K)) := B.leviEmbedding F p.1 * t p.2
  have ht : Continuous t :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hq : Measurable q := ((leftQuotient_isOpenQuotientMap H).continuous.comp ht).measurable
  have hmult : Measurable mult :=
    (((B.leviEmbeddingContinuous F).continuous.comp continuous_fst).mul
      (ht.comp continuous_snd)).measurable
  have hG : μG = (μM.prod (μU.prod μK)).map mult := by
    have h := iwasawa_measure_eq B μG μM μU μK (glHaar_integralGL F r)
      (orbitalDescentLeviHaar_integral F B) (orbitalDescentRadicalHaar_integral B)
    have hassoc : (fun p : (M × U) × K =>
        B.leviEmbedding F p.1.1 * p.1.2.val * p.2.val) =
        mult ∘ (MeasurableEquiv.prodAssoc : (M × U) × K ≃ᵐ M × (U × K)) :=
      funext fun _ => mul_assoc _ _ _
    rwa [hassoc, ← Measure.map_map hmult MeasurableEquiv.prodAssoc.measurable, prodAssoc_prod] at h
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction H hH μH
  apply Measure.ext_of_lintegral
  intro f hf
  let w (g : G) : ℝ≥0∞ := f (leftQuotientMap H g) * ρ g
  have hw : Measurable w :=
    (hf.comp (leftQuotient_isOpenQuotientMap H).continuous.measurable).mul hρ.measurable
  have hslice (p : U × K) : (∫⁻ m, w (mult (m, p)) ∂μM) = f (q p) := by
    have hval (m : M) : w (mult (m, p)) = f (q p) * ρ ((e m).val * t p) := by
      change f (leftQuotientMap H (B.leviEmbedding F m * t p)) *
        (ρ (B.leviEmbedding F m * t p) : ℝ≥0∞) = _
      rw [← he m, leftQuotientMap_subgroup_mul]
    simp_rw [hval]
    rw [lintegral_const_mul _ (f := fun m => (ρ ((e m).val * t p) : ℝ≥0∞))
      (hρ.measurable.comp ((continuous_subtype_val.comp e.continuous).mul_const (t p)).measurable)]
    have hρ' : (∫⁻ m, ρ ((e m).val * t p) ∂μM) = 1 :=
      (lintegral_map_equiv (fun h : H => ρ (h.val * t p))
        e.toHomeomorph.toMeasurableEquiv).symm.trans (hρ.lintegral_eq_one (t p))
    rw [hρ', mul_one]
  calc
    ∫⁻ x, f x ∂ν = ∫⁻ g, w g ∂μG := hν.lintegral_eq_lintegral_mul_comp hH hρ hf
    _ = ∫⁻ p, ∫⁻ m, w (mult (m, p)) ∂μM ∂(μU.prod μK) := by
      rw [hG, lintegral_map hw hmult]
      exact lintegral_prod_symm (w ∘ mult) (hw.comp hmult).aemeasurable
    _ = ∫⁻ p, f (q p) ∂(μU.prod μK) := lintegral_congr hslice
    _ = ∫⁻ x, f x ∂(radicalCompactQuotientMeasure B H) := (lintegral_map hf hq).symm

/-- Every regular right-invariant measure on the quotient by the full Levi is a finite
nonnegative multiple of the normalized Iwasawa pushforward. -/
theorem exists_nnreal_smul_eq_radicalCompactQuotientMeasure (hH : IsClosed (H : Set G))
    (ν : Measure (LeftQuotient H)) [ν.Regular]
    (hν : ∀ g : G, MeasurePreserving (rightTranslate H g) ν ν) :
    ∃ c : ℝ≥0, ν = c • radicalCompactQuotientMeasure B H := by
  by_cases h : ν = 0
  · exact ⟨0, by simp [h]⟩
  let μH := (orbitalDescentLeviHaar F B).map e
  let _ : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology H :=
    inferInstanceAs (SecondCountableTopology (H : Set G))
  let _ : μH.IsHaarMeasure := e.isHaarMeasure_map _
  let _ : μH.IsMulRightInvariant := isMulRightInvariant_map e _
  let _ : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hν₀ := radicalCompactQuotientMeasure_isCompatible B H e he hH
  let _ : (radicalCompactQuotientMeasure B H).Regular := hν₀.regular
  obtain ⟨c, hc, hcν⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H hH μH ν
    (radicalCompactQuotientMeasure B H) h hν₀.nonzero hν hν₀.right_invariant
  refine ⟨NNReal.mk c hc.le, hcν.trans ?_⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hc.le, coe_nnreal_smul]

end Langlands.BaseChange
