import Langlands.Representation.Shahidi.CoarsePairFlatRead

/-! # The coarse pair integral as a composite of two adjacent integrals -/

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

local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃
local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) τ₂ τ₃
local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => Equiv.swap (0 : Fin 2) 1
local notation "z" => (![s₁, 0] : Fin 2 → ℂ)
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos a)
  (Nat.succ_pos (b + 1 + c)) σ₁ BC

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u_inner" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ u_inner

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

variable
  (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
  (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₛ" => firstPastPairCoarsePairSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => firstPastPairCoarseSourceSectionEquiv.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "M₁" => firstPairStagesOrderedSwap.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ U
set_option hygiene false in
set_option quotPrecheck false in
local notation "M₂" => lastPairStagesOrderedSwap.{uF, uV} F
  (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃ V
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
local notation "R" => firstPastPairCoarseFlattenedSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "L_end" => firstPairStagesFlatSource.{uF, uV} F
  (a := b) (b := c) (c := a) σ₂ σ₃ σ₁ s₂ s₃ s₁

set_option maxHeartbeats 500000 in
set_option maxRecDepth 3000 in
/-- The two adjacent exchanges send a coarse stage section to the ordered
product with the last pair on the left. -/
def firstPastPairCoarseOrderedMap (f : induced T D Y 0) : type_of% ((G₂).symm 0) := by
  with_reducible_and_instances exact (G₂).symm (M₂ (G₁ (M₁ ((G₀).symm (P f)))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "C" => firstPastPairCoarseOrderedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U V

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
/-- The literal coarse exchange, read in the ordered pair models, acts by
the composition of the first and last adjacent exchanges. -/
theorem firstPastPairCoarsePairTarget_read_of_integrals
    (v : ∀ i, Fin (S i).length → ℝ)
    (hu : (fun i j => (v i j : ℂ)) = u_inner)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ) [SigmaFinite ν.val.measure]
    (hY : ∀ i, (Y i).IsAdmissible)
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
    (hA₃ : IsIntertwiningIntegral («T» := T) (B := Q₁) ν.val.measure w₃ δ₁ z₁ A₃)
    (M : InducedMap T D πAB z (permutedBlocks w πAB) (permutedParameter (B := D) w z))
    (hM : IsIntertwiningIntegral («T» := T) (B := D) ν.val.measure w πAB z M)
    (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact HEq (twistedPairTargetSection σ₁ BC z (M (Eₛ f))) (C f)
    : Prop) := by
  let μ : AdditiveHaarMeasure F.Carrier := ν.val
  have hex := by
    with_reducible_and_instances
      exact firstPastPairCoarseFlatIntegral.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U V ψ ν
        hδ₁ hδ₂ hδ hU hV A₁ A₂ A₃ hA₁ hA₂ hA₃
  obtain ⟨A, hA, hFlat⟩ := hex
  have hFlatEval : HEq (A (R f)) (L_end (C f)) := by
    with_reducible_and_instances
      unfold firstPastPairCoarseFlattenedSource firstPastPairCoarseOrderedMap
      exact hFlat (P f)
  with_reducible_and_instances
    exact firstPastPairCoarsePairTarget_read_of_flat.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
      v hu μ hY A hA M hM f (C f) hFlatEval

end Langlands.Shahidi
