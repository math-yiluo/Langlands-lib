import Langlands.Representation.Shahidi.CoefficientGammaProducts
import Langlands.Representation.RankinSelberg.HighlyRamified.PairInductionGenericity

/-! # Rank-one padding for the local coefficient comparison -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

variable {a : ℕ}
  (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  (νJ : AdditiveHaarMeasure F.Carrier)

/-- Comparison for a fixed first representation against all generic
representations of a specified second rank. -/
abbrev RectangularLeviGammaComparisonAgainst (b : ℕ) : Prop :=
  ∀ B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier),
    IsGeneric ψ b B.representation →
    ∀ ω : F.Carrierˣ →* ℂˣ,
      Classification.HasGLCentralCharacter F.Carrier (b + 1) B.representation ω →
      IsRectangularLeviGammaComparison F ψ ν νJ A.representation B.representation ω

/-- The central character of the unramified character of rank one used
to extend the second inducing block. -/
abbrev unramifiedPaddingCharacter (z : ℂˣ) : F.Carrierˣ →* ℂˣ :=
  (((T).unramifiedCharacter z).comp (determinant (n := 1))).comp (GeneralLinear.scalar (n := 1))

set_option maxHeartbeats 1300000 in
private def rankOnePaddingProductEquiv {b : ℕ}
    (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear 1 F.Carrier)) :
    (twoBlockProductSmoothRep F (m := b) (n := 0) B C).representation.Equiv
      (HighlyRamified.pairInduced F B C) := by
  let D := twoBlockShape b 0
  let m := HighlyRamified.pairSizes b
  have hs (i : Fin 2) : D.size i = m i + 1 := by
    fin_cases i <;> rfl
  let π (i : Fin 2) : Representation ℂ (GeneralLinear (D.size i) F.Carrier)
      (pairCarrier B C i) :=
    pairFamily B.representation C.representation i
  let ρ (i : Fin 2) := (HighlyRamified.pairFamily F B C i).representation
  have e (i : Fin 2) : (hs i ▸ π i).Equiv (ρ i) := by
    refine Fin.cases (motive := fun j => (hs j ▸ π j).Equiv (ρ j)) ?_ ?_ i
    · exact Representation.Equiv.refl B.representation
    · intro j
      refine Fin.cases (motive := fun k => (hs k.succ ▸ π k.succ).Equiv (ρ k.succ)) ?_
        finZeroElim j
      exact Representation.Equiv.refl C.representation
  exact RankinSelberg.Padic.normalizedProductInducedEquiv_of_sizes F D m hs
    (HighlyRamified.pairSizes_sum b) π ρ e

set_option hygiene false in
set_option quotPrecheck false in
local notation "C[" z "]" => HighlyRamified.unramifiedRankOne.{uF, max uF uV} F z
set_option quotPrecheck false in
local notation "hPad" => (∀ z : ℂˣ, IsRectangularLeviGammaComparison F ψ ν νJ A.representation
  (C[z]).representation (unramifiedPaddingCharacter F z))

set_option maxHeartbeats 2800000 in
/-- Comparison in second rank one larger descends by padding the second
factor with a generic unramified rank-one character and cancelling it. -/
theorem rectangularLeviGammaComparisonAgainst_of_succ (b : ℕ)
    (hψ : (T).additiveConductor ψ = 0) (hA : IsGeneric ψ a A.representation)
    (hnext : RectangularLeviGammaComparisonAgainst F A ψ ν νJ (b + 1)) (hOne : hPad) :
    RectangularLeviGammaComparisonAgainst F A ψ ν νJ b := by
  intro B hB ωB hωB
  let _ : Infinite ℂˣ := HighlyRamified.infinite_units_complex
  obtain ⟨z, hz⟩ := (HighlyRamified.pairInductionGenericity.{uF, max uF uV} p F ψ b B hB).exists_notMem
  let C := C[z]
  let BC := twoBlockProductSmoothRep F (m := b) (n := 0) B C
  let ωC := unramifiedPaddingCharacter F z
  have hC := HighlyRamified.isGeneric_unramifiedRankOne.{uF, max uF uV} F ψ z
  have hωC := HighlyRamified.hasScalarCharacter_unramifiedRankOne.{uF, max uF uV} F z
  have hBC : IsGeneric ψ (b + 1) BC.representation :=
    (isGeneric_iff_of_equiv ψ (b + 1) (rankOnePaddingProductEquiv F B C)).2 (not_not.mp hz)
  have hωBC := hasGLCentralCharacter_twoBlockProduct.{uF, uV} F B C hωB hωC
  exact (rectangularLeviGammaComparison_product_iff.{uF, uV} F A B C ψ ν νJ hψ
    hA hB hC hBC ωB ωC (hOne z)).1 (hnext BC hBC _ hωBC)

/-- The equal-rank comparison and the unramified rank-one comparisons
imply comparison against every generic representation of no larger rank. -/
theorem rectangularLeviGammaComparisonAgainst_of_equalRank
    (hψ : (T).additiveConductor ψ = 0) (hA : IsGeneric ψ a A.representation)
    (hEq : RectangularLeviGammaComparisonAgainst F A ψ ν νJ a) (hOne : hPad) :
    ∀ b ≤ a, RectangularLeviGammaComparisonAgainst F A ψ ν νJ b := by
  have h (d : ℕ) : ∀ b, b + d = a → RectangularLeviGammaComparisonAgainst F A ψ ν νJ b := by
    induction d with
    | zero =>
      intro b hb
      have he : b = a := by simpa using hb
      subst b
      exact hEq
    | succ d ih =>
      intro b hb
      exact rectangularLeviGammaComparisonAgainst_of_succ F A ψ ν νJ b hψ hA
        (ih (b + 1) (by omega)) hOne
  intro b hb
  exact h (a - b) b (by omega)

end Langlands.Shahidi
