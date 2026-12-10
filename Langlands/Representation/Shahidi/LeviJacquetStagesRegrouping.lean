import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetStagesFlatIntegral

/-! # Regrouping the flat adjacent integral sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))

local notation "B_L" => threeBlocksRight (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "B_R" => threeBlocks (a + 1) (b + 1) (c + 1)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "π₁₂" => twoBlockInduced F a b σ₁.representation σ₂.representation
local notation "π₂₃" => twoBlockInduced F b c σ₂.representation σ₃.representation
local notation "π_L" => twoBlockInduced F (a + 1 + b) c π₁₂ σ₃.representation
local notation "π_R" => twoBlockInduced F a (b + 1 + c) σ₁.representation π₂₃
local notation "σ₀" => threeBlockSmoothFamily σ₁ σ₂ σ₃

set_option maxHeartbeats 1500000 in
/-- The left flattening with the source written as the canonical nested
two-block induction. -/
def leftNestedToFlatCanonical : Representation.Equiv π_L
    ((T).normalizedProductInduced B_L (fun i => (σ₀ i).representation)) := by
  have E := leftNestedToFlat.{uF, uV} F T σ₁ σ₂ σ₃
  dsimp +instances only [twoBlockInduced, twoBlockShape, PadicField.canonicalNormalizedProductInduced,
    Nat.succ_eq_add_one] at E ⊢
  exact E

set_option maxHeartbeats 1500000 in
/-- The right flattening with the source written as the canonical nested
two-block induction. -/
def rightNestedToFlatCanonical : Representation.Equiv π_R
    ((T).normalizedProductInduced B_R (fun i => (σ₀ i).representation)) := by
  have E := rightNestedToFlat.{uF, uV} F T σ₁ σ₂ σ₃
  dsimp +instances only [twoBlockInduced, twoBlockShape, PadicField.canonicalNormalizedProductInduced,
    Nat.succ_eq_add_one] at E ⊢
  exact E

variable (s₁ s₂ s₃ : ℂ)

local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃

section FirstPair

local notation "D" => twoBlockShape (a + 1 + b) c
local notation "S" => rightRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => firstPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
local notation "z" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ z

set_option hygiene false in
set_option quotPrecheck false in
local notation "E₁" => (T).normalizedProductInducedEquiv D (zeroTwistEquiv T Y)
set_option hygiene false in
set_option quotPrecheck false in
local notation "E₂" => (T).normalizedProductInducedEquiv D
  (firstPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a + 1 + b) (n := c)
    («π₁» := twoBlockInduced F a b (τ₁).representation (τ₂).representation)
    («π₂» := (τ₃).representation)
    (firstPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option maxHeartbeats 1200000 in
private theorem firstPairStagesToNested_heq (f : induced T D Y 0) :
    HEq (firstPairStagesToNested.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f) (P f) := by
  unfold firstPairStagesToNested zeroTwistPairProductEquiv
  have h := Representation.Equiv.trans_apply E₁ E₂ f
  have hh := heq_of_eq h.symm
  dsimp +instances only [twoBlockInduced, twoBlockShape,
    PadicField.canonicalNormalizedProductInduced, Nat.succ_eq_add_one] at hh ⊢
  with_reducible_and_instances exact hh

set_option maxHeartbeats 2200000 in
private theorem firstPairStagesFlatten_eq_leftNestedToFlat_onStages
    (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact firstPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ (P f) =
          leftNestedToFlatCanonical.{uF, uV} F τ₁ τ₂ τ₃ (P f)
    : Prop) := by
  have h₁ := firstPairStagesFlatten_apply.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have h₂ := firstPairStagesFlatCast_coarseStagesEquiv.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have h₃ := firstPairStagesToNested_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  let E := leftNestedToFlat.{uF, uV} F T τ₁ τ₂ τ₃
  unfold firstPairStagesToNested at h₂ h₃
  dsimp +instances only [twoBlockInduced, twoBlockShape,
    PadicField.canonicalNormalizedProductInduced, Nat.succ_eq_add_one] at h₃ E
  have he := by with_reducible_and_instances exact eq_of_heq h₃
  have h₄ := by with_reducible_and_instances exact DFunLike.congr_arg E he
  unfold leftNestedToFlatCanonical
  dsimp +instances only [E, id, twoBlockInduced, twoBlockShape,
    PadicField.canonicalNormalizedProductInduced, Nat.succ_eq_add_one] at h₁ h₂ h₄ ⊢
  with_reducible_and_instances exact h₁.trans (h₂.trans h₄)

set_option maxHeartbeats 1500000 in
/-- The first adjacent stage flattening is the canonical flattening of the
nested product \((AB)C\). -/
theorem firstPairStagesFlatten_eq_leftNestedToFlat (f : type_of% (P 0)) :
    (by
      with_reducible_and_instances
        exact firstPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f =
          leftNestedToFlatCanonical.{uF, uV} F τ₁ τ₂ τ₃ f
    : Prop) := by
  have h := firstPairStagesFlatten_eq_leftNestedToFlat_onStages.{uF, uV}
    F σ₁ σ₂ σ₃ s₁ s₂ s₃ ((P).symm f)
  have hp := Representation.Equiv.apply_symm_apply P f
  have h₁ := by
    with_reducible_and_instances
      exact congrArg (firstPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃) hp
  have h₂ := by
    with_reducible_and_instances
      exact DFunLike.congr_arg (leftNestedToFlatCanonical.{uF, uV} F τ₁ τ₂ τ₃) hp
  with_reducible_and_instances exact h₁.symm.trans (h.trans h₂)

end FirstPair

section LastPair

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
local notation "z" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ z

set_option hygiene false in
set_option quotPrecheck false in
local notation "E₁" => (T).normalizedProductInducedEquiv D (zeroTwistEquiv T Y)
set_option hygiene false in
set_option quotPrecheck false in
local notation "E₂" => (T).normalizedProductInducedEquiv D
  (lastPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a) (n := b + 1 + c)
    («π₁» := (τ₁).representation)
    («π₂» := twoBlockInduced F b c (τ₂).representation (τ₃).representation)
    (lastPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option maxHeartbeats 1200000 in
private theorem lastPairStagesToNested_heq (f : induced T D Y 0) :
    HEq (lastPairStagesToNested.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f) (P f) := by
  unfold lastPairStagesToNested zeroTwistPairProductEquiv
  have h := Representation.Equiv.trans_apply E₁ E₂ f
  have hh := heq_of_eq h.symm
  dsimp +instances only [twoBlockInduced, twoBlockShape,
    PadicField.canonicalNormalizedProductInduced, Nat.succ_eq_add_one] at hh ⊢
  with_reducible_and_instances exact hh

set_option maxHeartbeats 2200000 in
private theorem lastPairStagesFlatten_eq_rightNestedToFlat_onStages
    (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact lastPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ (P f) =
          rightNestedToFlatCanonical.{uF, uV} F τ₁ τ₂ τ₃ (P f)
    : Prop) := by
  have h₁ := lastPairStagesFlatten_apply.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have h₂ := lastPairStagesFlatCast_coarseStagesEquiv.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have h₃ := lastPairStagesToNested_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  let E := rightNestedToFlat.{uF, uV} F T τ₁ τ₂ τ₃
  unfold lastPairStagesToNested at h₂ h₃
  dsimp +instances only [twoBlockInduced, twoBlockShape,
    PadicField.canonicalNormalizedProductInduced, Nat.succ_eq_add_one] at h₃ E
  have he := by with_reducible_and_instances exact eq_of_heq h₃
  have h₄ := by with_reducible_and_instances exact DFunLike.congr_arg E he
  unfold rightNestedToFlatCanonical
  dsimp +instances only [E, id, twoBlockInduced, twoBlockShape,
    PadicField.canonicalNormalizedProductInduced, Nat.succ_eq_add_one] at h₁ h₂ h₄ ⊢
  with_reducible_and_instances exact h₁.trans (h₂.trans h₄)

set_option maxHeartbeats 1500000 in
/-- The last adjacent stage flattening is the canonical flattening of the
nested product \(A(BC)\). -/
theorem lastPairStagesFlatten_eq_rightNestedToFlat (f : type_of% (P 0)) :
    (by
      with_reducible_and_instances
        exact lastPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f =
          rightNestedToFlatCanonical.{uF, uV} F τ₁ τ₂ τ₃ f
    : Prop) := by
  have h := lastPairStagesFlatten_eq_rightNestedToFlat_onStages.{uF, uV}
    F σ₁ σ₂ σ₃ s₁ s₂ s₃ ((P).symm f)
  have hp := Representation.Equiv.apply_symm_apply P f
  have h₁ := by
    with_reducible_and_instances
      exact congrArg (lastPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃) hp
  have h₂ := by
    with_reducible_and_instances
      exact DFunLike.congr_arg (rightNestedToFlatCanonical.{uF, uV} F τ₁ τ₂ τ₃) hp
  with_reducible_and_instances exact h₁.symm.trans (h.trans h₂)

end LastPair

end Langlands.Shahidi
