import Langlands.Representation.Shahidi.LeviJacquetAdjacentFlatComposition

/-! # Transport of the fine integral to the coarse refinement -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric MeasureTheory NormalizedIntertwining Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a.succ F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b.succ F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear c.succ F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃

set_option hygiene false in
set_option quotPrecheck false in
local notation "G" => leviJacquetRegrouping.{uF, uV} F (a := a) (b := b) (c := c)
  (τ₁).representation (τ₂).representation (τ₃).representation
  (τ₁).isSmooth (τ₂).isSmooth (τ₃).isSmooth

set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => firstPairStagesFlatSource.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => lastPairStagesFlatSource.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1300000 in
/-- The two raw flat sources identify under the ordered Jacquet regrouping. -/
theorem lastPairStagesFlatSource_heq_firstPairStagesFlatSource_regroup
    (g : type_of% ((G).symm 0)) :
    (by with_reducible_and_instances exact HEq (R (G g)) (L g) : Prop) := by
  let h := G g
  have hl := firstPairStagesFlatten_eq_leftNestedToFlat.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ g
  have hr := lastPairStagesFlatten_eq_rightNestedToFlat.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ h
  have hg := leviJacquetRegrouping_flat_heq.{uF, uV} F τ₁ τ₂ τ₃ g
  have hs := lastPairStagesFlatSource_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ h
  have ht := firstPairStagesFlatSource_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ g
  dsimp only [h] at hs hr
  with_reducible_and_instances
    exact hs.symm.trans ((heq_of_eq hr).trans (hg.trans ((heq_of_eq hl).symm.trans ht)))

local notation "D₁" => twoBlockShape (a + 1 + b) c
local notation "S₁" => rightRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "Q₁" => BlockShape.flatten D₁ S₁
local notation "D₂" => twoBlockShape a (b + 1 + c)
local notation "S₂" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "Q₂" => BlockShape.flatten D₂ S₂
local notation "w₁" => firstPastPairFlatPermutation (a := a) (b := b) (c := c)

/-- The permutation on the fine blocks induced by the coarse exchange
of \(A\) and \(BC\). -/
abbrev firstPastPairCoarseRefinedPermutation : Equiv.Perm (Fin (BlockShape.length Q₂)) :=
  refinedPermutation D₂ S₂ (Equiv.swap (0 : Fin 2) 1)

local notation "w₂" => firstPastPairCoarseRefinedPermutation (a := a) (b := b) (c := c)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ₁" => flattenedSmoothFamily F T D₁ S₁
  (firstPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃)
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ₂" => flattenedSmoothFamily F T D₂ S₂
  (lastPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃)
local notation "z₁" => flatParameter D₁ S₁
  (firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃)
local notation "z₂" => flatParameter D₂ S₂
  (lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃)
local notation "hN" => Nat.add_assoc a.succ b.succ c.succ

private theorem firstPastPairCoarseShape_heq : HEq Q₁ Q₂ := by
  apply shape_heq_of_rankCast (hN)
  refine BlockShape.ext_of_size rfl ?_
  intro i
  fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
private theorem firstPastPairCoarseBlocks_heq : HEq δ₁ δ₂ := by
  apply blocks_heq_of_rankCast T hN firstPastPairCoarseShape_heq rfl
  intro i
  fin_cases i <;> rfl

private theorem firstPastPairCoarseParameters_heq : HEq z₁ z₂ := by
  apply heq_of_eq
  funext i
  fin_cases i <;> rfl

private theorem firstPastPairCoarsePermutation_heq : HEq w₁ w₂ := by
  apply heq_of_eq
  let w : Equiv.Perm (Fin 3) := blockDiagonalPermutation D₁ S₁
    (firstPairSwapFamily a.succ b.succ c.succ (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c))
  have hw : w = Equiv.swap (0 : Fin 3) 1 :=
    blockDiagonalPermutation_firstPair a.succ b.succ c.succ
      (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
  change Equiv.swap (1 : Fin 3) 2 * w = _
  rw [hw]
  exact (refinedPermutation_firstPastPair a.succ b.succ c.succ
    (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)).symm

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 3000 in
/-- The fine integral for the two adjacent swaps transports to the refined
permutation of the coarse exchange, with the same values on agreeing sections. -/
theorem firstPastPair_coarseFlatIntegral_transport
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (A : InducedMap T Q₁ δ₁ z₁ (permutedBlocks (B := Q₁) w₁ δ₁)
      (permutedParameter (B := Q₁) w₁ z₁))
    (hA : IsIntertwiningIntegral («T» := T) (B := Q₁) μ w₁ δ₁ z₁ A) :
    ∃ A' : InducedMap T Q₂ δ₂ z₂ (permutedBlocks (B := Q₂) w₂ δ₂)
        (permutedParameter (B := Q₂) w₂ z₂),
      IsIntertwiningIntegral («T» := T) (B := Q₂) μ w₂ δ₂ z₂ A' ∧
      ∀ (f : induced T Q₁ δ₁ z₁) (f' : induced T Q₂ δ₂ z₂),
        HEq f f' → HEq (A f) (A' f') := by
  have hshape := firstPastPairCoarseShape_heq (a := a) (b := b) (c := c)
  have hblocks := firstPastPairCoarseBlocks_heq F σ₁ σ₂ σ₃
  have hparam := firstPastPairCoarseParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃
  have hperm := firstPastPairCoarsePermutation_heq (a := a) (b := b) (c := c)
  with_reducible_and_instances
    exact exists_intertwiningIntegral_of_rankShape_heq.{uF, max uF uV} T μ hN
      (B := Q₁) (B' := Q₂) hshape (π := δ₁) (π' := δ₂) hblocks
      (s := z₁) (s' := z₂) hparam (w := w₁) (w' := w₂) hperm A hA

end Langlands.Shahidi
