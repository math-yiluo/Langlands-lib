import Langlands.Representation.Shahidi.LeviJacquetCoarseFlatTransport

/-! # The fine integral in the ordered coarse exchange -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "D₀" => twoBlockShape a (b + 1 + c)
local notation "S₀" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "Q₀" => BlockShape.flatten D₀ S₀
local notation "w₀" => firstPastPairCoarseRefinedPermutation (a := a) (b := b) (c := c)
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ₀" => lastPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
local notation "t₀" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "δ₀" => flattenedSmoothFamily F T D₀ S₀ ρ₀
local notation "z₀" => flatParameter D₀ S₀ t₀

/-- The fine intertwining map on the refinement of the coarse exchange
from \(A(BC)\) to \((BC)A\). -/
abbrev FirstPastPairRefinedMap :=
  InducedMap T Q₀ δ₀ z₀ (permutedBlocks (B := Q₀) w₀ δ₀)
    (permutedParameter (B := Q₀) w₀ z₀)

local notation "D₁" => twoBlockShape (a + 1 + b) c
local notation "S₁" => rightRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "Q₁" => BlockShape.flatten D₁ S₁
local notation "w₁" => blockDiagonalPermutation D₁ S₁
  (firstPairSwapFamily a.succ b.succ c.succ (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c))
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ₁" => firstPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
local notation "t₁" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "δ₁" => flattenedSmoothFamily F T D₁ S₁ ρ₁
local notation "z₁" => flatParameter D₁ S₁ t₁

local notation "D₂" => twoBlockShape b (a + 1 + c)
local notation "S₂" => leftRefinement b.succ a.succ c.succ
  (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)
local notation "Q₂" => BlockShape.flatten D₂ S₂
local notation "w₂" => blockDiagonalPermutation D₂ S₂
  (lastPairSwapFamily b.succ a.succ c.succ (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c))
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ₂" => lastPairStagesBlocks.{uF, uV} F T (a := b) (b := a) (c := c) σ₂ σ₁ σ₃
local notation "t₂" => lastPairStagesParameters (a := b) (b := a) (c := c) s₂ s₁ s₃
local notation "δ₂" => flattenedSmoothFamily F T D₂ S₂ ρ₂
local notation "z₂" => flatParameter D₂ S₂ t₂

local notation "w₃" => firstPastPairFlatPermutation (a := a) (b := b) (c := c)
local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "G₀" => leviJacquetRegrouping.{uF, uV} F (a := a) (b := b) (c := c)
  (τ₁).representation (τ₂).representation (τ₃).representation
  (τ₁).isSmooth (τ₂).isSmooth (τ₃).isSmooth
set_option hygiene false in
set_option quotPrecheck false in
local notation "G₁" => leviJacquetRegrouping.{uF, uV} F (a := b) (b := a) (c := c)
  (τ₂).representation (τ₁).representation (τ₃).representation
  (τ₂).isSmooth (τ₁).isSmooth (τ₃).isSmooth
set_option hygiene false in
set_option quotPrecheck false in
local notation "G₂" => leviJacquetRegrouping.{uF, uV} F (a := b) (b := c) (c := a)
  (τ₂).representation (τ₃).representation (τ₁).representation
  (τ₂).isSmooth (τ₃).isSmooth (τ₁).isSmooth

set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => firstPairStagesFlatSource.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => lastPairStagesFlatSource.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "L_end" => firstPairStagesFlatSource.{uF, uV} F
  (a := b) (b := c) (c := a) σ₂ σ₃ σ₁ s₂ s₃ s₁
set_option hygiene false in
set_option quotPrecheck false in
local notation "R_end" => lastPairStagesFlatSource.{uF, uV} F
  (a := b) (b := c) (c := a) σ₂ σ₃ σ₁ s₂ s₃ s₁

variable (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
  (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "M₁" => firstPairStagesOrderedSwap.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ U
set_option hygiene false in
set_option quotPrecheck false in
local notation "M₂" => lastPairStagesOrderedSwap.{uF, uV} F
  (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃ V
set_option maxHeartbeats 200000 in
set_option maxRecDepth 3000 in
/-- The fine integral for the refined coarse exchange carries each flattened
source section to the flattening of the ordered composite of adjacent maps. -/
theorem firstPastPairCoarseFlatIntegral
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ) [SigmaFinite ν.val.measure]
    (hδ₁ : ∀ i j, (ρ₁ i j).IsAdmissible) (hδ₂ : ∀ i j, (ρ₂ i j).IsAdmissible)
    (hδ : ∀ i, Representation.IsIrreducible (δ₁ i).representation ∧ (δ₁ i).IsAdmissible)
    (hU : FirstPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν.val s₁ s₂ s₃ U)
    (hV : LastPairStagesIsIntegral.{uF, uV} F σ₂ σ₁ σ₃ ν.val s₂ s₁ s₃ V)
    (A₁ : InducedMap T Q₁ δ₁ z₁ (permutedBlocks (B := Q₁) w₁ δ₁)
      (permutedParameter (B := Q₁) w₁ z₁))
    (A₂ : InducedMap T Q₂ δ₂ z₂ (permutedBlocks (B := Q₂) w₂ δ₂)
      (permutedParameter (B := Q₂) w₂ z₂))
    (A₃ : InducedMap T Q₁ δ₁ z₁ (permutedBlocks (B := Q₁) w₃ δ₁)
      (permutedParameter (B := Q₁) w₃ z₁))
    (hA₁ : IsIntertwiningIntegral («T» := T) (B := Q₁) ν.val.measure w₁ δ₁ z₁ A₁)
    (hA₂ : IsIntertwiningIntegral («T» := T) (B := Q₂) ν.val.measure w₂ δ₂ z₂ A₂)
    (hA₃ : IsIntertwiningIntegral («T» := T) (B := Q₁) ν.val.measure w₃ δ₁ z₁ A₃) :
    (by
      let μ : AdditiveHaarMeasure F.Carrier := ν.val
      with_reducible_and_instances
        exact ∃ A : FirstPastPairRefinedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃,
          IsIntertwiningIntegral («T» := T) (B := Q₀) μ.measure w₀ δ₀ z₀ A ∧
          ∀ f : type_of% (G₀ 0),
            HEq (A (R f)) (L_end ((G₂).symm (M₂ (G₁ (M₁ ((G₀).symm f))))))
    : Prop) := by
  let μ : AdditiveHaarMeasure F.Carrier := ν.val
  have hex := by
    with_reducible_and_instances
      exact firstPastPair_coarseFlatIntegral_transport.{uF, uV} F (a := a) (b := b) (c := c)
        σ₁ σ₂ σ₃ s₁ s₂ s₃ μ.measure A₃ hA₃
  obtain ⟨A, hA, htransport⟩ := hex
  refine ⟨A, hA, fun f => ?_⟩
  let g := (G₀).symm f
  have hs :=
    lastPairStagesFlatSource_heq_firstPairStagesFlatSource_regroup.{uF, uV}
      F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ g
  have he := by
    with_reducible_and_instances exact congrArg R (Representation.Equiv.apply_symm_apply G₀ f)
  have ht := by
    with_reducible_and_instances exact htransport (L g) (R f) (hs.symm.trans (heq_of_eq he))
  have hflat := by
    with_reducible_and_instances
      exact firstPastPairFlatIntegral.{uF, uV} F (a := a) (b := b) (c := c)
        σ₁ σ₂ σ₃ s₁ s₂ s₃ U V ψ ν hδ₁ hδ₂ hδ hU hV A₁ A₂ A₃ hA₁ hA₂ hA₃ g
  let y := M₂ (G₁ (M₁ g))
  have hy :=
    lastPairStagesFlatSource_heq.{uF, uV} F (a := b) (b := c) (c := a) σ₂ σ₃ σ₁ s₂ s₃ s₁ y
  have hlast :=
    lastPairStagesFlatSource_heq_firstPairStagesFlatSource_regroup.{uF, uV}
      F (a := b) (b := c) (c := a) σ₂ σ₃ σ₁ s₂ s₃ s₁ ((G₂).symm y)
  have he' := by
    with_reducible_and_instances exact congrArg R_end (Representation.Equiv.apply_symm_apply G₂ y)
  with_reducible_and_instances
    exact ht.symm.trans (hflat.symm.trans (hy.trans ((heq_of_eq he'.symm).trans hlast)))

end Langlands.Shahidi
