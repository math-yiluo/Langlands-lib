import Langlands.Shimura.Unitary.HarrisBallMeasure
import Langlands.Shimura.Unitary.HarrisBallTrivialization
import Langlands.Shimura.Unitary.HarrisBallInducedContinuity

/-! # Haar measure in ball and compact coordinates -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "B" => HarrisNegativeBall r

instance : (ballMeasureOnSubtype r).IsOpenPosMeasure where
  open_pos U hU hne := by
    rw [ballMeasureOnSubtype, comap_subtype_coe_apply measurableSet_harrisNegativeBallSet]
    exact (ballMeasure_pos_of_isOpen ((isOpen_harrisNegativeBallSet r).isOpenMap_subtype_val _ hU)
      (hne.image _) (Subtype.coe_image_subset _ _)).ne'

variable {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "s" => (harrisBallSection I d : B → G)

/-- Each group element preserves the invariant measure on the subtype ball. -/
theorem measurePreserving_harrisBall_smul (g : G) :
    MeasurePreserving (g • · : B → B) (ballMeasureOnSubtype r) (ballMeasureOnSubtype r) := by
  have hact : Measurable (g • · : B → B) :=
    (continuous_harrisBallAction.comp (continuous_const.prodMk continuous_id)).measurable
  have hval : MeasurableEmbedding (Subtype.val : B → Fin r → ℂ) :=
    MeasurableEmbedding.subtype_coe measurableSet_harrisNegativeBallSet
  have hcoordinates := measurePreserving_harrisBallCoordinates
    (harrisUnitaryMatrix_preserves_signature g)
  refine ⟨hact, hval.map_injective ?_⟩
  rw [Measure.map_map hval.measurable hact,
    show Subtype.val ∘ (g • · : B → B) =
        (fun z => harrisBallCoordinates (harrisUnitaryMatrix g d, z)) ∘ Subtype.val from
      funext (harrisBall_smul_val g), ← Measure.map_map hcoordinates.measurable hval.measurable,
    measurePreserving_ballSubtype_val.map_eq, hcoordinates.map_eq]

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]
  [MeasurableSpace (harrisUnitaryCompact (r + 1) I d)]
  [BorelSpace (harrisUnitaryCompact (r + 1) I d)]

private local instance : CompactSpace K := compactSpace_harrisUnitaryCompact (r + 1) I d

/-- The pushforward of the ball measure times a compact-factor measure. -/
def harrisBallHaarMeasure (η : Measure K) : Measure G :=
  Measure.map (harrisBallTrivialization I d) ((ballMeasureOnSubtype r).prod η)

private theorem lintegral_harrisBallHaarMeasure (η : Measure K) [SFinite η]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂harrisBallHaarMeasure η =
      ∫⁻ z, ∫⁻ k, f (s z * (k : G)) ∂η ∂ballMeasureOnSubtype r := by
  have he := (harrisBallTrivialization (r := r) I d).continuous.measurable
  rw [harrisBallHaarMeasure, lintegral_map hf he]
  exact lintegral_prod _ (hf.comp he).aemeasurable

/-- The product measure in ball and compact coordinates is left Haar on the group. -/
theorem isHaarMeasure_harrisBallHaarMeasure (η : Measure K) [η.IsHaarMeasure] :
    (harrisBallHaarMeasure η).IsHaarMeasure := by
  let e : B × K ≃ₜ G := harrisBallTrivialization I d
  refine
    { toIsFiniteMeasureOnCompacts := ⟨fun S hS => ?_⟩
      toIsMulLeftInvariant := ⟨fun g => ?_⟩
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }
  · rw [harrisBallHaarMeasure, Measure.map_apply e.continuous.measurable hS.measurableSet]
    exact (e.isCompact_preimage.mpr hS).measure_lt_top
  · apply Measure.ext_of_lintegral _
    intro f hf
    let c (z : B) : K := (e.symm (g * s z)).2
    have hc (z : B) : s (g • z) * (c z : G) = g * s z := by
      have hz : (e.symm (g * s z)).1 = g • z := by
        change (g * s z) • harrisBallOrigin r = _
        rw [mul_smul, harrisBallSection_smul_origin]
      have hx := e.apply_symm_apply (g * s z)
      change s ((e.symm (g * s z)).1) * (c z : G) = g * s z at hx
      rwa [hz] at hx
    have hfprod : Measurable (fun p : B × K => f (s p.1 * (p.2 : G))) :=
      hf.comp e.continuous.measurable
    have hfleft (z : B) : Measurable (fun k : K => f (s z * (k : G))) := by
      have hk : Measurable (fun k : K => (z, k)) := measurable_const.prodMk measurable_id
      have hcomp := hfprod.comp hk
      exact hcomp
    have hfg : Measurable (fun x : G => f (g * x)) := hf.comp (measurable_const_mul g)
    rw [lintegral_map hf (measurable_const_mul g),
      lintegral_harrisBallHaarMeasure η hfg, lintegral_harrisBallHaarMeasure η hf]
    calc
      (∫⁻ z, ∫⁻ k, f (g * (s z * (k : G))) ∂η ∂ballMeasureOnSubtype r) =
          ∫⁻ z, ∫⁻ k, f (s (g • z) * (k : G)) ∂η ∂ballMeasureOnSubtype r := by
        refine lintegral_congr fun z => ?_
        calc
          (∫⁻ k, f (g * (s z * (k : G))) ∂η) =
              ∫⁻ k : K, f (s (g • z) * ((c z * k : K) : G)) ∂η := by
            refine lintegral_congr fun k => congrArg f ?_
            change g * (s z * (k : G)) = s (g • z) * ((c z : G) * (k : G))
            rw [← mul_assoc, ← mul_assoc, hc]
          _ = ∫⁻ k, f (s (g • z) * (k : G)) ∂η :=
            (measurePreserving_mul_left η (c z)).lintegral_comp (hfleft (g • z))
      _ = ∫⁻ z, ∫⁻ k, f (s z * (k : G)) ∂η ∂ballMeasureOnSubtype r :=
        (measurePreserving_harrisBall_smul g).lintegral_comp (hfprod.lintegral_prod_right')

/-- Haar integration is iterated ball and compact integration up to one positive scalar. -/
theorem exists_harrisBallHaar_lintegral (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure K) [η.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μ = c •
        (∫⁻ z, ∫⁻ k, f (s z * (k : G)) ∂η ∂ballMeasureOnSubtype r) := by
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let : SecondCountableTopology (I → A) :=
    inferInstanceAs (SecondCountableTopology (I → Fin (r + 1) → Fin (r + 1) → ℂ))
  let : SecondCountableTopology (I → A)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (I → A)ˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology _
  let ν := harrisBallHaarMeasure η
  let : ν.IsHaarMeasure := isHaarMeasure_harrisBallHaarMeasure η
  refine ⟨Measure.haarScalarFactor μ ν, Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν,
    fun f hf => ?_⟩
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ ν]
  rw [lintegral_smul_measure, lintegral_harrisBallHaarMeasure η hf]

end Langlands.Shimura
