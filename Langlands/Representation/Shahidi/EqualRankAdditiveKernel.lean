import Langlands.Representation.Shahidi.EqualRankExchangeMeasure
import Langlands.Representation.RankinSelberg.AdjacentRankCompactMatrixIntegrability

/-! # The equal-rank kernel in additive coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear MeasureTheory RankinSelberg.AdjacentCompactMatrix
open scoped NNReal

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
private local instance glBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier

/-- Convert a kernel for the invertible-coordinate Haar measure into an
additive-coordinate kernel, with value zero on singular matrices. -/
def equalRankExchangeAdditiveKernel (k : G → ℂ) : Mat → ℂ :=
  matrixZeroExtension F n (fun g => (equalRankDeterminantDensity F n g)⁻¹ • k g)

theorem equalRankExchangeAdditiveKernel_apply (k : G → ℂ) (g : G) :
    equalRankExchangeAdditiveKernel F n k g.val =
      (equalRankDeterminantDensity F n g)⁻¹ • k g :=
  matrixZeroExtension_apply F n _ g

theorem equalRankExchangeAdditiveKernel_of_singular (k : G → ℂ) {X : Mat}
    (hX : X ∉ Set.range (Units.val : G → Mat)) :
    equalRankExchangeAdditiveKernel F n k X = 0 :=
  matrixZeroExtension_of_not_mem_range F n _ X hX

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 3500000 in
/-- Integrability and the scalar integral of the additive kernel against a
test agree with those of the original kernel against the pulled-back test. -/
theorem equalRank_integral_exchangeAdditiveKernel
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (k : G → ℂ) (φ : Mat → ℂ) :
    let a (X : Mat) := equalRankExchangeAdditiveKernel F n k X * φ X
    let b (g : G) := k g * φ g.val
    let η := equalRankExchangeHaar F n μ
    (Integrable a μ ↔ Integrable b η) ∧ (∫ X, a X ∂μ) = ∫ g, b g ∂η := by
  dsimp only
  let a (X : Mat) := equalRankExchangeAdditiveKernel F n k X * φ X
  let b (g : G) := k g * φ g.val
  let η := equalRankExchangeHaar F n μ
  have ha (X : Mat) (hX : X ∉ Set.range (Units.val : G → Mat)) : a X = 0 := by
    dsimp only [a]
    rw [equalRankExchangeAdditiveKernel_of_singular F n k hX, zero_mul]
  have he : (fun g : G => equalRankDeterminantDensity F n g⁻¹ • a (g⁻¹).val) =
      fun g => b g⁻¹ := by
    funext g
    generalize g⁻¹ = h
    have hd : equalRankDeterminantDensity F n h ≠ 0 := by
      change ((T).determinantNorm (n + 1) h : ℝ≥0) ^ (n + 1) ≠ 0
      exact pow_ne_zero _ (Units.ne_zero _)
    dsimp only [a, b]
    rw [equalRankExchangeAdditiveKernel_apply, ← smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hd, one_smul]
  obtain ⟨hI, hE⟩ := equalRank_integral_invertedCoordinate F n μ a ha
  change (Integrable a μ ↔ Integrable
    (fun g : G => equalRankDeterminantDensity F n g⁻¹ • a (g⁻¹).val) η) at hI
  change (∫ X, a X ∂μ) = ∫ g : G, equalRankDeterminantDensity F n g⁻¹ • a (g⁻¹).val ∂η at hE
  rw [he] at hI hE
  let : η.IsInvInvariant := equalRankExchangeHaar_isInvInvariant F n μ
  have hInv : Integrable (fun g : G => b g⁻¹) η ↔ Integrable b η :=
    (MeasureTheory.Measure.measurePreserving_inv η).integrable_comp_emb measurableEmbedding_inv
      (g := b)
  exact ⟨hI.trans hInv, hE.trans (integral_inv_eq_self b η)⟩

end Langlands.Shahidi
