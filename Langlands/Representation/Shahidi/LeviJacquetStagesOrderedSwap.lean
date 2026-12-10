import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetHalfPlaneComposition

/-! # Adjacent stage operators on ordered products -/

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

open private blockIdentity swapABLinear swapACLinear
  from Langlands.Representation.Shahidi.LeviJacquetSwapComposition
open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private firstPairSwapBlockRank
  from Langlands.Representation.Shahidi.LeviJacquetFirstSwapInducedMap
open private lastPairSwapBlockRank
  from Langlands.Representation.Shahidi.LeviJacquetLastSwapInducedMap

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "π₁" =>
  SmoothRep.representation (factorTwist F T (d := a + 1) σ₁ s₁)
local notation "π₂" =>
  SmoothRep.representation (factorTwist F T (d := b + 1) σ₂ s₂)
local notation "π₃" =>
  SmoothRep.representation (factorTwist F T (d := c + 1) σ₃ s₃)

section FirstPair

local notation "D" => twoBlockShape (a + 1 + b) c
local notation "S" => rightRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => firstPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S_w" => blockDiagonalRefinement D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => firstPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "z" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z_w" => (fun i => permutedParameter (w i) (z i))
local notation "Y" => innerBlocks T D S δ z
local notation "Y_w" => innerBlocks T D S_w δ_w z_w

variable (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "A_L" => firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U
set_option hygiene false in
set_option quotPrecheck false in
local notation "P_L" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a + 1 + b) (n := c)
    («π₁» := twoBlockInduced F a b π₁ π₂) («π₂» := π₃)
    (firstPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q_L" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := b + 1 + a) (n := c)
    («π₁» := twoBlockInduced F b a π₂ π₁) («π₂» := π₃)
    (firstPairStagesFactors.{uF, uV} F T (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃)
set_option hygiene false in
set_option quotPrecheck false in
local notation "E_L" =>
  firstPairSwapSourceRankCast.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1500000 in
private abbrev firstPairOrderedSingleton : type_of% (A_L 1) := blockIdentity F (r := c) π₃

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 3000 in
private theorem firstPairStagesOrderedSingleton_eq (ν : AdditiveHaarMeasure F.Carrier)
    (hU : FirstPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ U) :
    A_L 1 = firstPairOrderedSingleton.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact firstPairStagesInducingMaps_singleton_apply.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ U (μ := ν.measure) hU x

set_option maxHeartbeats 2800000 in
/-- The first ordered adjacent section map acts by the ordered pair map
on the first block and the identity on the singleton. -/
abbrev firstPairStagesOrderedSwap :=
  swapABLinear.{uF, uV} F (a := a) (b := b) (c := c)
    π₁ π₂ π₃
    (by with_reducible_and_instances exact firstPairStagesOrderedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
/-- Removing the outer zero twists sends the first stage integral to
the ordered adjacent section map. -/
theorem firstPairStagesToNested_inducedBlockMap
    (ν : AdditiveHaarMeasure F.Carrier)
    (hU : FirstPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ U)
    (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact Q_L (E_L (inducedBlockMap («T» := T) (B := D) (π := Y) (π' := Y_w) U 0 f)) =
          firstPairStagesOrderedSwap.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ U (P_L f)
    : Prop) := by
  have hr := firstPairStagesRankCast_inducedBlockMap.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ U f
  have hi := firstPairStagesOrderedSingleton_eq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U ν hU
  let act (v : type_of% (A_L 1)) :=
    (twoBlockInducedMapRank.{uF, max uF uV} F (firstPairSwapBlockRank a b) (rfl : c = c)
      («π₁» := twoBlockInduced F a b π₁ π₂) («π₂» := π₃)
      (σ₁ := twoBlockInduced F b a π₂ π₁) (σ₂ := π₃) (A_L 0) v).toLinearMap (P_L f)
  have he := congrArg act hi
  unfold firstPairStagesOrderedSwap firstPairStagesOrderedMap firstPairSwapSourceRankCast
  refine Eq.trans ?_ he
  unfold act firstPairStagesInducingMaps firstPairStagesTargetFactors
  with_reducible_and_instances exact hr

end FirstPair

section LastPair

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => lastPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S_w" => blockDiagonalRefinement D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "z" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z_w" => (fun i => permutedParameter (w i) (z i))
local notation "Y" => innerBlocks T D S δ z
local notation "Y_w" => innerBlocks T D S_w δ_w z_w

variable (V : LastPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "A_R" => lastPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ V
set_option hygiene false in
set_option quotPrecheck false in
local notation "P_R" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a) (n := b + 1 + c)
    («π₁» := π₁) («π₂» := twoBlockInduced F b c π₂ π₃)
    (lastPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q_R" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a) (n := c + 1 + b)
    («π₁» := π₁) («π₂» := twoBlockInduced F c b π₃ π₂)
    (lastPairStagesFactors.{uF, uV} F T (a := a) (b := c) (c := b) σ₁ σ₃ σ₂ s₁ s₃ s₂)
set_option hygiene false in
set_option quotPrecheck false in
local notation "E_R" =>
  lastPairSwapSourceRankCast.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1500000 in
private abbrev lastPairOrderedSingleton : type_of% (A_R 0) := blockIdentity F (r := a) π₁

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 3000 in
private theorem lastPairStagesOrderedSingleton_eq (ν : AdditiveHaarMeasure F.Carrier)
    (hV : LastPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ V) :
    A_R 0 = lastPairOrderedSingleton.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact lastPairStagesInducingMaps_singleton_apply.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ V (μ := ν.measure) hV x

set_option maxHeartbeats 2800000 in
/-- The last ordered adjacent section map acts by the identity on the
singleton and by the ordered pair map on the last block. -/
abbrev lastPairStagesOrderedSwap :=
  swapACLinear.{uF, uV} F (a := b) (b := a) (c := c)
    π₂ π₁ π₃
    (by with_reducible_and_instances exact lastPairStagesOrderedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ V)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
/-- Removing the outer zero twists sends the last stage integral to
the ordered adjacent section map. -/
theorem lastPairStagesToNested_inducedBlockMap
    (ν : AdditiveHaarMeasure F.Carrier)
    (hV : LastPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ V)
    (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact Q_R (E_R (inducedBlockMap («T» := T) (B := D) (π := Y) (π' := Y_w) V 0 f)) =
          lastPairStagesOrderedSwap.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ V (P_R f)
    : Prop) := by
  have hr := lastPairStagesRankCast_inducedBlockMap.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ V f
  have hi := lastPairStagesOrderedSingleton_eq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ V ν hV
  let act (v : type_of% (A_R 0)) :=
    (twoBlockInducedMapRank.{uF, max uF uV} F (rfl : a = a) (lastPairSwapBlockRank b c)
      («π₁» := π₁) («π₂» := twoBlockInduced F b c π₂ π₃)
      (σ₁ := π₁) (σ₂ := twoBlockInduced F c b π₃ π₂) v (A_R 1)).toLinearMap (P_R f)
  have he := congrArg act hi
  unfold lastPairStagesOrderedSwap lastPairStagesOrderedMap lastPairSwapSourceRankCast
  refine Eq.trans ?_ he
  unfold act lastPairStagesInducingMaps lastPairStagesTargetFactors
  with_reducible_and_instances exact hr

end LastPair

end Langlands.Shahidi
