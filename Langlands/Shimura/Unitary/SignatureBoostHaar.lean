import Langlands.Group.StarPolarIwasawa
import Langlands.Shimura.Unitary.SignatureBoostTrivialization
import Langlands.Shimura.Unitary.SignatureBoostVolume
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar measure in rectangular boost coordinates

The global boost coordinates push forward flat measure times compact Haar
measure to left Haar measure on the split-signature unitary group.
-/

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "Cross" => Matrix α β ℂ
local notation "K" => Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ
local notation "G" => signatureSplitUnitary α β
local notation "s" => (signatureBoostSection : Cross → G)
local notation "j" => (signatureBlockDiagonal : K →* G)

private local instance {l m : Type*} [Fintype l] [Fintype m] :
    SecondCountableTopology (Matrix l m ℂ) :=
  inferInstanceAs (SecondCountableTopology (l → m → ℂ))

private local instance : CompactSpace K := by
  let : CompactSpace (Matrix.unitaryGroup α ℂ) :=
    isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  let : CompactSpace (Matrix.unitaryGroup β ℂ) :=
    isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  infer_instance

/-- The product coordinates give local compactness of the split-signature group. -/
theorem locallyCompactSpace_signatureSplitUnitary : LocallyCompactSpace G := by
  let : LocallyCompactSpace Cross := inferInstanceAs (LocallyCompactSpace (α → β → ℂ))
  exact (signatureBoostTrivialization : Cross × K ≃ₜ G).symm.isOpenEmbedding.locallyCompactSpace

/-- The product coordinates give second countability of the split-signature group. -/
theorem secondCountableTopology_signatureSplitUnitary : SecondCountableTopology G := by
  let : SecondCountableTopology (Matrix.unitaryGroup α ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (Matrix.unitaryGroup β ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact (signatureBoostTrivialization : Cross × K ≃ₜ G).symm.secondCountableTopology

variable [MeasurableSpace (Matrix α β ℂ)] [BorelSpace (Matrix α β ℂ)]
  [MeasurableSpace (Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ)]
  [BorelSpace (Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ)]
  [MeasurableSpace (signatureSplitUnitary α β)] [BorelSpace (signatureSplitUnitary α β)]

/-- Push forward flat measure on the rectangular block times Haar on the compact factor. -/
def signatureBoostHaarMeasure (ν : Measure Cross) (η : Measure K) : Measure G :=
  Measure.map signatureBoostTrivialization (ν.prod η)

theorem lintegral_signatureBoostHaarMeasure (ν : Measure Cross) (η : Measure K) [SFinite η]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂signatureBoostHaarMeasure ν η =
      ∫⁻ B, ∫⁻ k, f (s B * j k) ∂η ∂ν := by
  have he := (signatureBoostTrivialization : Cross × K ≃ₜ G).continuous.measurable
  rw [signatureBoostHaarMeasure, lintegral_map hf he]
  exact lintegral_prod _ (hf.comp he).aemeasurable

set_option maxHeartbeats 600000 in
/-- The product of flat rectangular measure and compact Haar measure becomes left Haar. -/
theorem isHaarMeasure_signatureBoostHaarMeasure (ν : Measure Cross) [ν.IsAddHaarMeasure]
    (η : Measure K) [η.IsHaarMeasure] :
    (signatureBoostHaarMeasure ν η).IsHaarMeasure := by
  let e : Cross × K ≃ₜ G := signatureBoostTrivialization
  refine
    { toIsFiniteMeasureOnCompacts := ⟨fun S hS => ?_⟩
      toIsMulLeftInvariant := ⟨fun g => ?_⟩
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }
  · rw [signatureBoostHaarMeasure, Measure.map_apply e.continuous.measurable hS.measurableSet]
    exact (e.isCompact_preimage.mpr hS).measure_lt_top
  · apply Measure.ext_of_lintegral _
    intro f hf
    let act := signatureBoostAction (signatureSplitUnitaryMatrix g)
    let c (B : Cross) : K := (e.symm (g * s B)).2
    have hc (B : Cross) : s (act B) * j (c B) = g * s B :=
      e.apply_symm_apply (g * s B)
    have hfprod : Measurable (fun p : Cross × K => f (s p.1 * j p.2)) :=
      hf.comp e.continuous.measurable
    have hfleft (B : Cross) : Measurable (fun k : K => f (s B * j k)) := by
      have hB : Measurable (fun k : K => (B, k)) := measurable_const.prodMk measurable_id
      have hcomp := hfprod.comp hB
      exact hcomp
    have hg : Measurable (fun x : G => g * x) := measurable_const_mul g
    have hfg : Measurable (fun x : G => f (g * x)) := hf.comp hg
    calc
      _ = ∫⁻ x, f (g * x) ∂signatureBoostHaarMeasure ν η := lintegral_map hf hg
      _ = ∫⁻ B, ∫⁻ k, f (g * (s B * j k)) ∂η ∂ν :=
        lintegral_signatureBoostHaarMeasure ν η hfg
      (∫⁻ B, ∫⁻ k, f (g * (s B * j k)) ∂η ∂ν) =
          ∫⁻ B, ∫⁻ k, f (s (act B) * j k) ∂η ∂ν := by
        refine lintegral_congr fun B => ?_
        calc
          (∫⁻ k, f (g * (s B * j k)) ∂η) =
              ∫⁻ k, f (s (act B) * j (c B * k)) ∂η := by
            refine lintegral_congr fun k => congrArg f ?_
            rw [map_mul, ← mul_assoc, ← mul_assoc, hc]
          _ = ∫⁻ k, f (s (act B) * j k) ∂η :=
            (measurePreserving_mul_left η (c B)).lintegral_comp (hfleft (act B))
      _ = ∫⁻ B, ∫⁻ k, f (s B * j k) ∂η ∂ν :=
        (measurePreserving_signatureBoostAction (signatureSplitUnitaryMatrix_preserves g)
          ν).lintegral_comp (hfprod.lintegral_prod_right')
      _ = _ := (lintegral_signatureBoostHaarMeasure ν η hf).symm

/-- Any left Haar measure is a positive scalar multiple of the product measure. -/
theorem exists_eq_smul_signatureBoostHaarMeasure (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure Cross) [ν.IsAddHaarMeasure] (η : Measure K) [η.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • signatureBoostHaarMeasure ν η := by
  let : LocallyCompactSpace G := locallyCompactSpace_signatureSplitUnitary
  let : SecondCountableTopology G := secondCountableTopology_signatureSplitUnitary
  let μ₀ := signatureBoostHaarMeasure ν η
  let : μ₀.IsHaarMeasure := isHaarMeasure_signatureBoostHaarMeasure ν η
  exact ⟨Measure.haarScalarFactor μ μ₀, Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀,
    Measure.isMulLeftInvariant_eq_smul μ μ₀⟩

end

end Langlands.Shimura
