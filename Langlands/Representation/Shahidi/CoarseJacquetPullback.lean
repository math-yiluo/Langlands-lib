import Langlands.Representation.Shahidi.CoarsePairComposition

/-! # Jacquet pullback on the ordered coarse stage sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private ComputesJacquet
  from Langlands.Representation.Shahidi.LeviJacquetSwapComposition

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)
  (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
  (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃)

local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃
local notation "π₁" => SmoothRep.representation τ₁
local notation "π₂" => SmoothRep.representation τ₂
local notation "π₃" => SmoothRep.representation τ₃
local notation "πAB" => twoBlockInduced F a b π₁ π₂
local notation "πBA" => twoBlockInduced F b a π₂ π₁
local notation "πAC" => twoBlockInduced F a c π₁ π₃
local notation "πCA" => twoBlockInduced F c a π₃ π₁
local notation "πBC" => twoBlockInduced F b c π₂ π₃
local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u_inner" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ u_inner
local notation "YSrc" => induced T D Y 0

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => firstPastPairCoarseSourceSectionEquiv.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "C" => firstPastPairCoarseOrderedMap.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ U V

set_option hygiene false in
set_option quotPrecheck false in
local notation "U₀" => firstPairStagesOrderedMap.{uF, uV} F (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃ U
set_option hygiene false in
set_option quotPrecheck false in
local notation "V₀" => lastPairStagesOrderedMap.{uF, uV} F (a := b) (b := a) (c := c)
  σ₂ σ₁ σ₃ s₂ s₁ s₃ V

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3000 in
private theorem firstPastPairCoarseOrderedMap_eq_swapComposition (f : YSrc) :
    (by
      with_reducible_and_instances
        exact C f = leviJacquetSwapComposition.{uF, uV} F (a := a) (b := b) (c := c)
          π₁ π₂ π₃
          (by with_reducible_and_instances exact U₀)
          (by with_reducible_and_instances exact V₀)
          (τ₁).isSmooth (τ₂).isSmooth (τ₃).isSmooth (P f)
    : Prop) := by
  unfold firstPastPairCoarseOrderedMap leviJacquetSwapComposition
    firstPairStagesOrderedSwap lastPairStagesOrderedSwap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.Equiv.coe_symm]
  all_goals with_reducible_and_instances rfl

set_option maxHeartbeats 850000 in
/-- The pointwise pullback equation for Jacquet forms in the ordered coarse
source and target section models. -/
abbrev FirstPastPairCoarseJacquetPullback
    (J₀ : TwoBlockInducedCarrier F a (b + 1 + c) π₁ πBC →ₗ[ℂ] ℂ)
    (J₅ : TwoBlockInducedCarrier F (b + 1 + c) a πBC π₁ →ₗ[ℂ] ℂ) (d : ℂ) : Prop :=
  ∀ f : YSrc, (by with_reducible_and_instances exact J₅ (C f) = d * J₀ (P f) : Prop)

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
/-- The two adjacent Jacquet pullbacks give the pullback on coarse stage
sections, with the Jacquet form on the last pair fixed. -/
theorem firstPastPairCoarseOrderedMap_pullback_of_pairEquations
    (h₁ : IsOfWhittakerType a (standardCharacter ψ a) π₁)
    (h₂ : IsOfWhittakerType b (standardCharacter ψ b) π₂)
    (h₃ : IsOfWhittakerType c (standardCharacter ψ c) π₃)
    (ℓ₁ : glFunctionals ψ a π₁) (ℓ₂ : glFunctionals ψ b π₂) (ℓ₃ : glFunctionals ψ c π₃)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0) (hℓ₃ : ℓ₃.val ≠ 0)
    (JBC : glFunctionals ψ (b + 1 + c) πBC)
    (hBC : ComputesJacquet.{uF, uV} F ψ ν b c π₂ π₃ ℓ₂.val ℓ₃.val JBC.val)
    (J₀ : glFunctionals ψ (a + 1 + (b + 1 + c)) (twoBlockInduced F a (b + 1 + c) π₁ πBC))
    (J₅ : glFunctionals ψ (b + 1 + c + 1 + a) (twoBlockInduced F (b + 1 + c) a πBC π₁))
    (hJ₀ : ComputesJacquet.{uF, uV} F ψ ν a (b + 1 + c) π₁ πBC ℓ₁.val JBC.val J₀.val)
    (hJ₅ : ComputesJacquet.{uF, uV} F ψ ν (b + 1 + c) a πBC π₁ JBC.val ℓ₁.val J₅.val)
    (d₁ d₂ : ℂ)
    (hU : ∀ (J : TwoBlockInducedCarrier F a b π₁ π₂ →ₗ[ℂ] ℂ)
      (J' : TwoBlockInducedCarrier F b a π₂ π₁ →ₗ[ℂ] ℂ),
        ComputesJacquet.{uF, uV} F ψ ν a b π₁ π₂ ℓ₁.val ℓ₂.val J →
        ComputesJacquet.{uF, uV} F ψ ν b a π₂ π₁ ℓ₂.val ℓ₁.val J' →
        ∀ x : TwoBlockInducedCarrier F a b π₁ π₂,
          (by with_reducible_and_instances exact J' (U₀ x) = d₁ * J x : Prop))
    (hV : ∀ (J : TwoBlockInducedCarrier F a c π₁ π₃ →ₗ[ℂ] ℂ)
      (J' : TwoBlockInducedCarrier F c a π₃ π₁ →ₗ[ℂ] ℂ),
        ComputesJacquet.{uF, uV} F ψ ν a c π₁ π₃ ℓ₁.val ℓ₃.val J →
        ComputesJacquet.{uF, uV} F ψ ν c a π₃ π₁ ℓ₃.val ℓ₁.val J' →
        ∀ x : TwoBlockInducedCarrier F a c π₁ π₃,
          (by with_reducible_and_instances exact J' (V₀ x) = d₂ * J x : Prop)) :
    FirstPastPairCoarseJacquetPullback.{uF, uV} F (a := a) (b := b) (c := c)
      σ₁ σ₂ σ₃ s₁ s₂ s₃ U V J₀.val J₅.val (d₁ * d₂) := by
  intro f
  with_reducible_and_instances
    have hc := firstPastPairCoarseOrderedMap_eq_swapComposition.{uF, uV} F
      (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ U V f
    refine (congrArg (fun x => J₅.val x) hc).trans ?_
    exact leviJacquetSwapComposition_pullback_of_pairEquations.{uF, uV} F
      (a := a) (b := b) (c := c) π₁ π₂ π₃ ψ ν U₀ V₀ h₁ h₂ h₃ ℓ₁ ℓ₂ ℓ₃ hℓ₁ hℓ₂ hℓ₃
      JBC hBC J₀ J₅ hJ₀ hJ₅ d₁ d₂ hU hV (P f)

end Langlands.Shahidi
