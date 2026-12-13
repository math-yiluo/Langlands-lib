import Langlands.Representation.Shahidi.AdjacentColumnFourier

/-! # The forward corank-one integral of an averaged translate -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixBorel : BorelSpace (Matrix (Fin (m + 1)) (Fin 1) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin (m + 1) → Fin 1 → F.Carrier))

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "Q" => LeftUnipotentQuotient m F.Carrier
local notation "abv" => normalizedAbsoluteValue T

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (W : WhittakerFunctions ψ (m + 1))

/-- The upper-left restriction of a Whittaker function. -/
def adjacentWhittakerRestriction : WhittakerFunctions ψ m where
  val g := W.val (rankInclusion 1 g)
  property u g := by
    change W.val (rankInclusion 1 (u.val * g)) = _
    rw [map_mul]
    change W.val ((corankOneUnipotent u).val * rankInclusion 1 g) = _
    rw [W.property, corankOne_standardCharacter]

/-- The upper column inserts the character of the last row. -/
theorem adjacentWhittaker_column (g : G) (X : XMat) :
    W.val (rankInclusion 1 g * upper r 1 F.Carrier X) =
      ψ.complex (∑ i, lastRow g i * X i 0) * W.val (rankInclusion 1 g) := by
  have he : upper r 1 F.Carrier (g.val * X) * rankInclusion 1 g =
      rankInclusion 1 g * upper r 1 F.Carrier X := by
    change upper r 1 F.Carrier (g.val * X) * blockSum (g, (1 : GeneralLinear 1 F.Carrier)) =
      blockSum (g, (1 : GeneralLinear 1 F.Carrier)) * upper r 1 F.Carrier X
    simpa only [Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      using upper_mul_blockSum 1 r (g.val * X) g (1 : GeneralLinear 1 F.Carrier)
  let u := upperToUnipotent r 1 F.Carrier (Multiplicative.ofAdd (g.val * X))
  rw [← he]
  change W.val (u.val * rankInclusion 1 g) = _
  rw [W.property]
  change (upperCharacter m 0 ψ (Multiplicative.ofAdd (g.val * X)) : ℂ) * _ = _
  rw [upperCharacter_apply, TwoBlockJacquet.sum_superdiagonal_upper, Matrix.mul_apply]
  rfl

variable (μ : AdditiveHaarMeasure F.Carrier) (j : ℕ)
local notation "P" => adjacentColumnBox F m ψ
local notation "μX" => rectangularMeasure μ r 1

/-- The phased integral of the upper-column translates on the conductor box. -/
def adjacentWhittakerAverage : WhittakerFunctions ψ r where
  val g := ∫ X in (P j : Set XMat), ψ.complex (-(X (Fin.last m) 0)) *
    W.val (g * upper r 1 F.Carrier X) ∂μX
  property u g := by
    change (∫ X in (P j : Set XMat), ψ.complex (-(X (Fin.last m) 0)) *
      W.val (u.val * g * upper r 1 F.Carrier X) ∂μX) = (standardCharacter ψ r u : ℂ) * _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with X
    rw [mul_assoc u.val, W.property, mul_left_comm]

local notation "A" => adjacentWhittakerAverage F m ψ W μ j
local notation "U" => adjacentWhittakerRestriction F m ψ W
local notation "Φ" => equalRankNormalizedLastRowTest F μ m j

theorem adjacentWhittakerAverage_apply (hμ : IsRowSelfDual ψ μ r) (g : G) :
    (A).val (rankInclusion 1 g) = Φ (lastRow g) * (U).val g := by
  change (∫ X in (P j : Set XMat), ψ.complex (-(X (Fin.last m) 0)) *
    W.val (rankInclusion 1 g * upper r 1 F.Carrier X) ∂μX) = _
  rw [← adjacentColumnBox_fourier F m μ ψ hμ, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with X
  rw [adjacentWhittaker_column, mul_assoc]
  rfl

variable (W' : InverseWhittakerFunctions ψ m) (s : ℂ)

theorem adjacentWhittakerAverage_integrand (hμ : IsRowSelfDual ψ μ r) :
    corankOneIntegrand ψ abv A W' s = equalRankIntegrand ψ abv U W' Φ (s - 1 / 2) := by
  funext q
  induction q using Quotient.inductionOn with
  | h g =>
    rw [corankOneIntegrand_mk, equalRankIntegrand_mk, adjacentWhittakerAverage_apply F m ψ W μ j hμ]
    ring

/-- Pointwise reduction to the normalized last-row problem, with unchanged
quotient measure and a shift of one half in the determinant exponent. -/
theorem adjacentWhittakerAverage_corankOne (hμ : IsRowSelfDual ψ μ r)
    [MeasurableSpace (LeftUnipotentQuotient m F.Carrier)] (ν : Measure Q) :
    (CorankOneConverges ψ abv ν A W' s ↔ EqualRankConverges ψ abv ν U W' Φ (s - 1 / 2)) ∧
      corankOneIntegral ψ abv ν A W' s = equalRankIntegral ψ abv ν U W' Φ (s - 1 / 2) := by
  unfold CorankOneConverges EqualRankConverges corankOneIntegral equalRankIntegral
  rw [adjacentWhittakerAverage_integrand F m ψ W μ j W' s hμ]
  exact ⟨Iff.rfl, rfl⟩

end Langlands.Shahidi
