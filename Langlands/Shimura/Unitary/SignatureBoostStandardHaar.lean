import Langlands.Shimura.Unitary.SignatureBoostHaar
import Langlands.Shimura.Unitary.SignatureBoostStandard
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Haar measure for the standard signature form in boost coordinates

The product measure in split coordinates transports to the unitary subgroup
for the signature matrix on `Fin n`.
-/

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {n r : ℕ}

local notation "Pos" => Fin (min n r)
local notation "Neg" => Fin (n - min n r)
local notation "Cross" => Matrix Pos Neg ℂ
local notation "K" => unitaryGroup Pos ℂ × unitaryGroup Neg ℂ
local notation "G" => signatureUnitary n r
local notation "S" => signatureSplitUnitary Pos Neg
local notation "e" => signatureBoostStandardTrivialization (n := n) (r := r)
local notation "E" => signatureSplitUnitaryEquiv (n := n) (r := r)

private local instance (m k : ℕ) : SecondCountableTopology (Matrix (Fin m) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℂ))

variable [MeasurableSpace (Matrix (Fin (min n r)) (Fin (n - min n r)) ℂ)]
  [BorelSpace (Matrix (Fin (min n r)) (Fin (n - min n r)) ℂ)]
  [MeasurableSpace (unitaryGroup (Fin (min n r)) ℂ × unitaryGroup (Fin (n - min n r)) ℂ)]
  [BorelSpace (unitaryGroup (Fin (min n r)) ℂ × unitaryGroup (Fin (n - min n r)) ℂ)]
  [MeasurableSpace (signatureUnitary n r)] [BorelSpace (signatureUnitary n r)]

/-- Flat rectangular measure times compact Haar in the standard signature group. -/
def signatureBoostStandardHaarMeasure (ν : Measure Cross) (η : Measure K) : Measure G :=
  Measure.map e (ν.prod η)

/-- The product formula gives a Haar measure on the actual unitary group on `Fin n`. -/
theorem isHaarMeasure_signatureBoostStandardHaarMeasure (ν : Measure Cross)
    [ν.IsAddHaarMeasure] (η : Measure K) [η.IsHaarMeasure] :
    (signatureBoostStandardHaarMeasure ν η).IsHaarMeasure := by
  let : MeasurableSpace S := borel _
  let : BorelSpace S := ⟨rfl⟩
  let : (signatureBoostHaarMeasure (α := Pos) (β := Neg) ν η).IsHaarMeasure :=
    isHaarMeasure_signatureBoostHaarMeasure ν η
  have h := (E).isHaarMeasure_map (signatureBoostHaarMeasure (α := Pos) (β := Neg) ν η)
  have hE : Measurable (E : S → G) := (E).continuous.measurable
  rw [signatureBoostHaarMeasure, Measure.map_map hE
    (signatureBoostTrivialization : Cross × K ≃ₜ S).continuous.measurable] at h
  exact h

theorem lintegral_signatureBoostStandardHaarMeasure (ν : Measure Cross)
    (η : Measure K) [SFinite η] {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂signatureBoostStandardHaarMeasure ν η =
      ∫⁻ B, ∫⁻ k, f (e (B, k)) ∂η ∂ν := by
  rw [signatureBoostStandardHaarMeasure, lintegral_map hf (e).continuous.measurable]
  exact lintegral_prod _ (hf.comp (e).continuous.measurable).aemeasurable

theorem integral_signatureBoostStandardHaarMeasure {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ν : Measure Cross) [SFinite ν]
    (η : Measure K) [SFinite η]
    {f : G → F} (hf : Integrable f (signatureBoostStandardHaarMeasure ν η)) :
    ∫ g, f g ∂signatureBoostStandardHaarMeasure ν η =
      ∫ B, ∫ k, f (e (B, k)) ∂η ∂ν := by
  let hpres : MeasurePreserving e (ν.prod η) (signatureBoostStandardHaarMeasure ν η) :=
    ⟨(e).continuous.measurable, rfl⟩
  rw [← hpres.integral_comp (e).measurableEmbedding]
  exact integral_prod _ (hpres.integrable_comp_of_integrable hf)

/-- All Haar measures on the standard signature group have these product
coordinates after multiplication by a positive constant. -/
theorem exists_eq_smul_signatureBoostStandardHaarMeasure (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure Cross) [ν.IsAddHaarMeasure] (η : Measure K) [η.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • signatureBoostStandardHaarMeasure ν η := by
  let : LocallyCompactSpace S := locallyCompactSpace_signatureSplitUnitary
  let : SecondCountableTopology S := secondCountableTopology_signatureSplitUnitary
  let : LocallyCompactSpace G := (E).symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology G := (E).symm.toHomeomorph.secondCountableTopology
  let μ₀ := signatureBoostStandardHaarMeasure ν η
  let : μ₀.IsHaarMeasure := isHaarMeasure_signatureBoostStandardHaarMeasure ν η
  exact ⟨Measure.haarScalarFactor μ μ₀, Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀,
    Measure.isMulLeftInvariant_eq_smul μ μ₀⟩

end

end Langlands.Shimura
