import Langlands.Shimura.Unitary.HarrisUnitaryQuotientPairing
import Langlands.Global.CompactDiscreteQuotientUnimodularityProof
import Langlands.Automorphic.OperatorDeterminantSliceMeasure

/-! # The Haar pairing on a compact arithmetic norm-one quotient -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Global Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "QΔ" => LeftQuotient Δ
local notation "FΔ" => harrisUnitarySmoothQuotient n I d Δ

private local instance : PolishSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (PolishSpace (Fin n → Fin n → ℂ))
private local instance : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
private local instance : PolishSpace (M)ᵐᵒᵖ :=
  (MulOpposite.opHomeomorph : M ≃ₜ (M)ᵐᵒᵖ).symm.isClosedEmbedding.polishSpace
private local instance : LocallyCompactSpace (M)ᵐᵒᵖ :=
  (MulOpposite.opHomeomorph : M ≃ₜ (M)ᵐᵒᵖ).symm.isClosedEmbedding.locallyCompactSpace
private local instance : PolishSpace Mˣ := Units.isClosedEmbedding_embedProduct.polishSpace
private local instance : LocallyCompactSpace Mˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : PolishSpace G¹ := (isClosed_harrisUnitaryGroup n I d).polishSpace
private local instance : LocallyCompactSpace G¹ := (isClosed_harrisUnitaryGroup n I d).locallyCompactSpace
private local instance : MeasurableSpace G¹ := borel G¹
private local instance : BorelSpace G¹ := ⟨rfl⟩

variable (hΔ : IsDiscrete (Δ : Set (HarrisUnitaryGroup n I d)))
  [hCompact : CompactSpace (LeftQuotient Δ)]

omit hCompact in
include hΔ in
private theorem quotient_borelSpace : BorelSpace QΔ := by
  let : T2Space QΔ := leftQuotient_t2Space Δ (Δ.isClosed_of_isDiscrete hΔ)
  exact LeftCosetSpace.quotient_borelSpace Δ

local notation "μΔ" => LeftCosetSpace.haarQuotientMeasure Δ hΔ

include hCompact in
private theorem quotient_haar_finite : IsFiniteMeasure μΔ := by
  let : IsLocallyFiniteMeasure μΔ := LeftCosetSpace.isLocallyFiniteMeasure_haarQuotientMeasure Δ hΔ
  infer_instance

include hCompact in
private theorem quotient_haar_rightTranslate (a : G¹) :
    MeasurePreserving (rightTranslate Δ a) μΔ μΔ := by
  let : (Measure.haar : Measure G¹).IsMulRightInvariant :=
    compactDiscreteQuotientHaarRightInvariant G¹ Δ hΔ inferInstance
  exact LeftCosetSpace.measurePreserving_rightTranslate_haarQuotientMeasure Δ hΔ a

/-- The integration pairing for the actual discrete quotient of ambient Haar measure. -/
def harrisUnitaryQuotientHaarPairing : FΔ →ₗ[ℂ] FΔ →ₗ⋆[ℂ] ℂ :=
  letI := quotient_borelSpace Δ hΔ
  letI := quotient_haar_finite Δ hΔ
  harrisUnitarySmoothPairing Δ μΔ

theorem harrisUnitaryQuotientHaarPairing_definite (f : FΔ)
    (hf : harrisUnitaryQuotientHaarPairing Δ hΔ f f = 0) : f = 0 := by
  let := quotient_borelSpace Δ hΔ
  let := quotient_haar_finite Δ hΔ
  let : (μΔ).IsOpenPosMeasure :=
    LeftCosetSpace.isOpenPosMeasure_discreteQuotientMeasure Δ hΔ Measure.haar
  exact harrisUnitarySmoothPairing_definite Δ μΔ f hf

/-- The diagonal of the Haar pairing is a nonnegative real number. -/
theorem harrisUnitaryQuotientHaarPairing_re_nonneg (f : FΔ) :
    0 ≤ (harrisUnitaryQuotientHaarPairing Δ hΔ f f).re := by
  let := quotient_borelSpace Δ hΔ
  let := quotient_haar_finite Δ hΔ
  exact harrisUnitarySmoothPairing_re_nonneg Δ μΔ f

theorem harrisUnitaryQuotientHaarPairing_eq_zero_of_re_eq_zero (f : FΔ)
    (h : (harrisUnitaryQuotientHaarPairing Δ hΔ f f).re = 0) : f = 0 := by
  let := quotient_borelSpace Δ hΔ
  let := quotient_haar_finite Δ hΔ
  let : (μΔ).IsOpenPosMeasure :=
    LeftCosetSpace.isOpenPosMeasure_discreteQuotientMeasure Δ hΔ Measure.haar
  exact harrisUnitarySmoothPairing_eq_zero_of_re_eq_zero Δ μΔ f h

theorem harrisUnitaryQuotientHaarPairing_compactAction
    (k : harrisUnitaryCompact n I d) (f g : FΔ) :
    harrisUnitaryQuotientHaarPairing Δ hΔ (harrisUnitarySmoothCompactAction n I d Δ k f)
      (harrisUnitarySmoothCompactAction n I d Δ k g) = harrisUnitaryQuotientHaarPairing Δ hΔ f g := by
  let := quotient_borelSpace Δ hΔ
  let := quotient_haar_finite Δ hΔ
  exact harrisUnitarySmoothPairing_rightTranslate Δ μΔ k.1
    (quotient_haar_rightTranslate Δ hΔ k.1) f g

theorem harrisUnitaryQuotientHaarPairing_realRightAction
    (Y : HarrisUnitaryLieModel n I d) (f g : FΔ) :
    harrisUnitaryQuotientHaarPairing Δ hΔ (harrisUnitaryRealRightAction Δ Y f) g =
      -harrisUnitaryQuotientHaarPairing Δ hΔ f (harrisUnitaryRealRightAction Δ Y g) := by
  let := quotient_borelSpace Δ hΔ
  let := quotient_haar_finite Δ hΔ
  exact harrisUnitarySmoothPairing_realRightAction Δ μΔ
    (quotient_haar_rightTranslate Δ hΔ) Y f g

end Langlands.Shimura
