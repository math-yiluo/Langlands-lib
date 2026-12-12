import Langlands.Representation.Shahidi.EqualRankPrincipalOrbitMass
import Langlands.Representation.RankinSelberg.UnipotentQuotient

/-! # The compatible exchange Haar measures with the canonical JPSS quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory MeasureTheory.Measure QuotientIntegration
open RankinSelberg
open scoped NNReal ENNReal

universe uF

section Compatibility

variable {G : Type uF} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
  [MeasurableSpace (LeftQuotient H)]
  {dg : Measure G} {dn : Measure H} [dn.IsMulRightInvariant]
  {μ : Measure (LeftQuotient H)}

/-- Scaling both group Haar measures by the same scalar preserves the
compatibility of the quotient measure. -/
theorem compatible_smul_group_and_subgroup (a : ℝ≥0) (h : IsCompatible H dg dn μ) :
    IsCompatible H (a • dg) (a • dn) μ := by
  have he (f : G → ℂ) : quotientAverage H (a • dn) f = fun x => (a : ℂ) * quotientAverage H dn f x := by
    funext x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    rw [quotientAverage_mk, quotientAverage_mk, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.real_smul]
  refine ⟨h.nonzero, h.regular, h.right_invariant, ?_, ?_⟩
  · intro f hcont hcs
    rw [he]
    exact (h.averaging_integrable f hcont hcs).const_mul _
  · intro f hcont hcs
    rw [he, integral_const_mul, h.integral_formula f hcont hcs,
      integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end Compatibility

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

variable (ν : AdditiveHaarMeasure F.Carrier) (n : ℕ)
local notation "N" => upperUnipotent (n + 1) F.Carrier
local notation "η" => equalRankExchangeHaar F n (rectangularMeasure ν (n + 1) (n + 1))

/-- The change from normalized general-linear Haar to exchange Haar. -/
def equalRankExchangeHaarScale : ℝ≥0 := by
  let : (η).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F ν n
  exact haarScalarFactor η (generalLinearHaar F.Carrier n)

theorem equalRankExchangeHaarScale_pos : 0 < equalRankExchangeHaarScale F ν n := by
  let : (η).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F ν n
  exact haarScalarFactor_pos_of_isHaarMeasure _ _

theorem equalRankExchangeHaar_eq_smul :
    η = equalRankExchangeHaarScale F ν n • generalLinearHaar F.Carrier n := by
  let : (η).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F ν n
  exact isMulLeftInvariant_eq_smul _ _

/-- The unipotent Haar measure compatible with exchange group Haar and
the canonical JPSS quotient measure. -/
def equalRankExchangeUnipotentHaar : Measure N :=
  equalRankExchangeHaarScale F ν n • unipotentHaar F.Carrier n

instance equalRankExchangeUnipotentHaar_rightInvariant :
    (equalRankExchangeUnipotentHaar F ν n).IsMulRightInvariant := by
  let := unipotentHaar_isMulRightInvariant F.Carrier n
  unfold equalRankExchangeUnipotentHaar
  infer_instance

instance equalRankExchangeUnipotentHaar_isHaar :
    (equalRankExchangeUnipotentHaar F ν n).IsHaarMeasure :=
  IsHaarMeasure.nnreal_smul _ (equalRankExchangeHaarScale_pos F ν n).ne'

instance equalRankExchangeUnipotentHaar_regular :
    (equalRankExchangeUnipotentHaar F ν n).Regular :=
  Measure.Regular.smul ENNReal.coe_ne_top

theorem equalRankExchangeUnipotentHaar_compatible :
    IsCompatible N η (equalRankExchangeUnipotentHaar F ν n)
      (unipotentQuotientHaar F.Carrier n) := by
  let := unipotentHaar_isMulRightInvariant F.Carrier n
  change IsCompatible N η (equalRankExchangeHaarScale F ν n • unipotentHaar F.Carrier n)
    (unipotentQuotientHaar F.Carrier n)
  rw [equalRankExchangeHaar_eq_smul F ν n]
  exact compatible_smul_group_and_subgroup _ (unipotentQuotientHaar_isCompatible F.Carrier n)

end Langlands.Shahidi
