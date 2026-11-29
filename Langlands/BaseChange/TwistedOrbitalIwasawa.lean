import Langlands.Analysis.Local.QuotientProductPushforward
import Langlands.BaseChange.TwistedVanDijk.Measures

/-! # Iwasawa integration on compatible orbital quotients -/

noncomputable section

namespace Langlands.BaseChange.TwistedVanDijk

open MeasureTheory MeasureTheory.Measure GeneralLinear QuotientIntegration
open scoped ENNReal NNReal

universe v

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]

local notation "G" => GeneralLinear n E
local notation "M" => B.Levi E
local notation "U" => B.unipotentSubgroup E
local notation "K" => integralGL E n

private theorem iwasawa_measure_eq_smul (μG : Measure G) [μG.IsHaarMeasure]
    (μM : Measure M) [μM.IsHaarMeasure]
    (μU : Measure U) [μU.IsHaarMeasure]
    (μK : Measure K) [μK.IsHaarMeasure] [IsProbabilityMeasure μK]
    (hM : μM {x | ∀ i, x i ∈ integralGL E (B.size i)} = 1)
    (hU : μU {y | (y : G) ∈ K} = 1) :
    μG = (μG K).toNNReal • (μM.prod (μU.prod μK)).map
      (fun x : M × (U × K) => B.leviEmbedding E x.1 * ((x.2.1 : G) * (x.2.2 : G))) := by
  let C : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨K, isCompact_integralGL n⟩, by
      rw [(isOpen_integralGL (E := E) n).interior_eq]
      exact ⟨1, (integralGL E n).one_mem⟩⟩
  let μ₁ : Measure G := haarMeasure C
  have : μ₁.IsHaarMeasure := isHaarMeasure_haarMeasure C
  have h₁ : μ₁ K = 1 := haarMeasure_self
  have h := iwasawa_measure_eq B μ₁ μM μU μK h₁ hM hU
  let mult : M × (U × K) → G := fun x =>
    B.leviEmbedding E x.1 * ((x.2.1 : G) * (x.2.2 : G))
  have hmult : Measurable mult :=
    ((B.leviEmbeddingContinuous E).continuous.comp continuous_fst |>.mul
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).measurable
  have hAssoc : (fun x : (M × U) × K =>
      B.leviEmbedding E x.1.1 * (x.1.2 : G) * (x.2 : G)) =
      mult ∘ (MeasurableEquiv.prodAssoc : (M × U) × K ≃ᵐ M × (U × K)) := by
    funext x
    exact mul_assoc _ _ _
  rw [hAssoc, ← map_map hmult MeasurableEquiv.prodAssoc.measurable, prodAssoc_prod] at h
  have hK : μG K ≠ ⊤ := (isCompact_integralGL (E := E) n).measure_lt_top.ne
  calc
    μG = μG K • μ₁ := haarMeasure_unique μG C
    _ = (μG K).toNNReal • μ₁ := by
      rw [← coe_nnreal_smul, ENNReal.coe_toNNReal hK]
    _ = _ := by rw [h]

/-- The ambient quotient measure is the scaled pushforward of the Levi quotient measure
times the radical and compact measures in Iwasawa coordinates. -/
theorem quotientMeasure_eq_smul_iwasawa
    (A : Subgroup M) (H : Subgroup G) (hA : IsClosed (A : Set M)) (hH : IsClosed (H : Set G))
    [MeasurableSpace (LeftQuotient A)] [BorelSpace (LeftQuotient A)]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (e : A ≃ₜ* H) (he : ∀ a : A, (e a).val = B.leviEmbedding E a.val)
    (μG : Measure G) [μG.IsHaarMeasure]
    (μM : Measure M) [μM.IsHaarMeasure]
    (μU : Measure U) [μU.IsHaarMeasure]
    (μK : Measure K) [μK.IsHaarMeasure] [IsProbabilityMeasure μK]
    (hM : μM {x | ∀ i, x i ∈ integralGL E (B.size i)} = 1)
    (hU : μU {y | (y : G) ∈ K} = 1)
    (μA : Measure A) [IsFiniteMeasureOnCompacts μA] [μA.IsMulRightInvariant]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (hmap : μA.map e = μH)
    (νM : Measure (LeftQuotient A)) (νG : Measure (LeftQuotient H))
    (hνM : IsCompatible A μM μA νM) (hνG : IsCompatible H μG μH νG) :
    νG = (μG K).toNNReal • (νM.prod (μU.prod μK)).map
      (quotientProductMap A H (B.leviEmbeddingContinuous E)
        (fun x : U × K => (x.1 : G) * (x.2 : G)) (fun a => he a ▸ (e a).property)) := by
  exact quotientMeasure_eq_smul_map_product A H (B.leviEmbeddingContinuous E) _
    hA hH ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
    e he μM μG μA μH hmap (μU.prod μK) νM νG hνM hνG _
    (iwasawa_measure_eq_smul B μG μM μU μK hM hU)

end Langlands.BaseChange.TwistedVanDijk
