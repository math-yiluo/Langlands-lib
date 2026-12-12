import Langlands.Representation.Shahidi.EqualRankHaarTransport
import Langlands.Representation.Shahidi.Induction
import Langlands.Representation.RankinSelberg.HaarSymmetriesProof

/-! # Inverting the equal-rank integration coordinate -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear MeasureTheory MeasureTheory.Measure RankinSelberg RankinSelberg.GLDeterminantDensity
open scoped NNReal ENNReal

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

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

variable (n : ℕ)

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier

/-- Multiplicative Haar measure on the invertible equal-rank coordinates,
with the determinant density determined by the given additive measure. -/
abbrev equalRankExchangeHaar (μ : Measure Mat) : Measure G :=
  weightedRestriction (n + 1) (T).normalizedAbsHom μ

/-- The density of additive matrix measure with respect to the
multiplicative measure on the invertible locus. -/
abbrev equalRankDeterminantDensity (g : G) : ℝ≥0 :=
  (T).normalizedAbsHom g.val.det ^ (n + 1)

theorem equalRankExchangeHaar_isInvInvariant (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    (equalRankExchangeHaar F n μ).IsInvInvariant := by
  obtain ⟨c, _, hc⟩ := padic_exists_weightedRestriction_eq_generalLinearHaar F T n μ
  let : (generalLinearHaar F.Carrier n).IsInvInvariant := (generalLinearHaarSymmetries F.Carrier n).1
  constructor
  change Measure.map Inv.inv (equalRankExchangeHaar F n μ) = _
  rw [equalRankExchangeHaar, hc, Measure.map_smul c measurable_inv.aemeasurable, map_inv_eq_self]

set_option maxHeartbeats 1300000 in
/-- Integrability and the scalar integral transfer from the additive matrix
measure to the multiplicative measure with the inverse matrix coordinate. -/
theorem equalRank_integral_invertedCoordinate (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (f : Mat → ℂ) (hf : ∀ X ∉ Set.range (Units.val : G → Mat), f X = 0) :
    let η := equalRankExchangeHaar F n μ
    let k (g : G) := equalRankDeterminantDensity F n g⁻¹ • f (g⁻¹).val
    (Integrable f μ ↔ Integrable k η) ∧ (∫ X, f X ∂μ) = ∫ g, k g ∂η := by
  dsimp only
  let η := equalRankExchangeHaar F n μ
  let d := equalRankDeterminantDensity F n
  let g (x : G) := d x • f x.val
  let S := Set.range (Units.val : G → Mat)
  let e := isOpenEmbedding_generalLinear_val (K := F.Carrier) (n + 1)
  have he : MeasurableEmbedding (Units.val : G → Mat) := e.measurableEmbedding
  have hS : MeasurableSet S := e.isOpen_range.measurableSet
  have hd : Measurable d :=
    ((T).continuous_normalizedAbsHom.comp Units.continuous_val.matrix_det).pow _
      |>.measurable
  have hfS : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx _
    · exact (Set.indicator_of_notMem hx _).trans (hf x hx).symm
  have hμ : (η.withDensity (fun x => (d x : ℝ≥0∞))).map Units.val = μ.restrict S := by
    have hAbs (x : F.Carrier) : (T).shahidiAbsoluteValue x = ((T).normalizedAbsHom x : ℝ) := rfl
    have h := matrixMeasureFromGeneralLinear_weightedRestriction
      (T).normalizedAbsHom (T).continuous_normalizedAbsHom (T).shahidiAbsoluteValue
      hAbs μ
    simpa only [matrixMeasureFromGeneralLinear, hAbs, η, equalRankExchangeHaar, d,
      equalRankDeterminantDensity, ENNReal.coe_pow, ENNReal.ofReal_coe_nnreal] using h
  let : η.IsInvInvariant := equalRankExchangeHaar_isInvInvariant F n μ
  constructor
  · calc
      Integrable f μ ↔ Integrable f (μ.restrict S) := by
        rw [← hfS, integrable_indicator_iff hS, hfS]
        rfl
      _ ↔ Integrable (fun x : G => f x.val) (η.withDensity (fun x => (d x : ℝ≥0∞))) := by
        rw [← hμ, he.integrable_map_iff]
        rfl
      _ ↔ Integrable g η := integrable_withDensity_iff_integrable_smul hd
      _ ↔ Integrable (fun x : G => g x⁻¹) η :=
        ((measurePreserving_inv η).integrable_comp_emb measurableEmbedding_inv).symm
  · calc
      (∫ x, f x ∂μ) = ∫ x in S, f x ∂μ := by rw [← integral_indicator hS, hfS]
      _ = ∫ x : G, f x.val ∂η.withDensity (fun x => (d x : ℝ≥0∞)) := by
        rw [← hμ, he.integral_map]
      _ = ∫ x : G, g x ∂η := integral_withDensity_eq_integral_smul hd _
      _ = ∫ x : G, g x⁻¹ ∂η := (integral_inv_eq_self g η).symm

end Langlands.Shahidi
