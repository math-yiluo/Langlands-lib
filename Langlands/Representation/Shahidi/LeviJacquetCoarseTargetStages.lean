import Langlands.Representation.Shahidi.LeviJacquetFlatSectionCasts
import Langlands.Representation.NormalizedIntertwining.AdjacentSwapRegularity
import Langlands.Representation.NormalizedIntertwining.RefinementInversions

/-! # The permuted coarse target in ordered stages -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => Equiv.swap (0 : Fin 2) 1
local notation "D_w" => permutedShape D w
local notation "S_w" => permutedRefinement D S w
local notation "D'" => twoBlockShape (b + 1 + c) a
local notation "S'" => rightRefinement b.succ c.succ a.succ
  (Nat.succ_pos b) (Nat.succ_pos c) (Nat.succ_pos a)
local notation "hN" => Nat.add_comm a.succ (b.succ + c.succ)

private theorem firstPastPairCoarseTargetShape_heq : HEq D_w D' :=
  permutedShape_twoBlocks_heq (Nat.succ_pos a) (Nat.succ_pos (b + 1 + c))

private theorem firstPastPairCoarseTargetInner_heq (i : Fin 2) : HEq (S_w i) (S' i) := by
  fin_cases i <;> rfl

private theorem firstPastPairCoarseTargetRefinement_heq : HEq S_w S' :=
  refinement_heq_of_cast hN firstPastPairCoarseTargetShape_heq rfl
    firstPastPairCoarseTargetInner_heq

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ'" => firstPairStagesBlocks.{uF, uV} F T σ₂ σ₃ σ₁
local notation "z" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "z'" => firstPairStagesParameters (a := b) (b := c) (c := a) s₂ s₃ s₁

private abbrev swappedStageBlocks (i : Fin (BlockShape.length D_w)) :
    Blocks.{uF, max uF uV} T (S_w i) :=
  δ (w⁻¹ i)

private abbrev swappedStageParameters (i : Fin (BlockShape.length D_w)) :
    Fin (BlockShape.length (S_w i)) → ℂ :=
  z (w⁻¹ i)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ_w" => swappedStageBlocks.{uF, uV} F σ₁ σ₂ σ₃
local notation "z_w" => swappedStageParameters (a := a) (b := b) (c := c) s₁ s₂ s₃

set_option maxHeartbeats 1200000 in
private theorem firstPastPairCoarseTargetBlocks_heq : HEq δ_w δ' := by
  apply refinedFamily_heq_of_cast (fun B => Blocks.{uF, max uF uV} T B) hN
    firstPastPairCoarseTargetShape_heq firstPastPairCoarseTargetRefinement_heq rfl
  intro i
  fin_cases i
  · apply blocks_heq_of_rankCast T (rfl : b.succ + c.succ = b.succ + c.succ)
      (firstPastPairCoarseTargetInner_heq (a := a) (b := b) (c := c) 0) rfl
    intro j
    fin_cases j <;> rfl
  · apply blocks_heq_of_rankCast T (rfl : a.succ = a.succ)
      (firstPastPairCoarseTargetInner_heq (a := a) (b := b) (c := c) 1) rfl
    intro j
    fin_cases j
    rfl

private theorem firstPastPairCoarseTargetParameters_heq : HEq z_w z' := by
  apply refinedFamily_heq_of_cast (fun B => Fin B.length → ℂ) hN
    firstPastPairCoarseTargetShape_heq firstPastPairCoarseTargetRefinement_heq rfl
  intro i
  fin_cases i <;> apply heq_of_eq <;> funext j <;> fin_cases j <;> rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "hδ" => firstPastPairCoarseTargetBlocks_heq.{uF, uV} F σ₁ σ₂ σ₃
local notation "hz" => firstPastPairCoarseTargetParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃

set_option maxHeartbeats 1200000 in
/-- Transport the permuted coarse stages to the ordered \((BC)A\) model. -/
def firstPastPairCoarseTargetRankCast :=
  coarseStagesSourceRankCast.{uF, max uF uV} T hN
    firstPastPairCoarseTargetShape_heq firstPastPairCoarseTargetRefinement_heq hδ hz

local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := b + 1 + c) (n := a)
    («π₁» := twoBlockInduced F b c (τ₂).representation (τ₃).representation)
    («π₂» := (τ₁).representation)
    (firstPairStagesFactors.{uF, uV} F T (a := b) (b := c) (c := a) σ₂ σ₃ σ₁ s₂ s₃ s₁)
set_option hygiene false in
set_option quotPrecheck false in
local notation "E" => firstPastPairCoarseTargetRankCast.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1200000 in
/-- The coarse target section in the pair induced from \(BC\) and \(A\). -/
def firstPastPairCoarseTargetSection
    (f : induced T D_w (innerBlocks T D_w S_w δ_w z_w) 0) : type_of% (P 0) := by
  with_reducible_and_instances exact P (E f)

set_option maxHeartbeats 2600000 in
/-- The coarse target flattened in permuted stages agrees with the raw flat
section of the ordered \((BC)A\) target. -/
theorem firstPastPairCoarseTargetStages
    (f : induced T D_w (innerBlocks T D_w S_w δ_w z_w) 0) :
    (by
      with_reducible_and_instances
        exact HEq (coarseStagesEquiv T D_w S_w δ_w z_w f)
          (firstPairStagesFlatSource.{uF, uV} F (a := b) (b := c) (c := a)
            σ₂ σ₃ σ₁ s₂ s₃ s₁ (firstPastPairCoarseTargetSection.{uF, uV}
              F σ₁ σ₂ σ₃ s₁ s₂ s₃ f))
    : Prop) := by
  with_reducible_and_instances
    have hr := coarseStagesRankCast_coarseStagesEquiv.{uF, max uF uV} T hN
      («D» := D_w) («D'» := D') (R := S_w) (R' := S')
      («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
      firstPastPairCoarseTargetShape_heq firstPastPairCoarseTargetRefinement_heq hδ hz f
    have hf := coarseStagesFlatRankCast_heq.{uF, max uF uV} T hN
      («D» := D_w) («D'» := D') (R := S_w) (R' := S')
      («δ» := δ_w) («δ'» := δ') («z» := z_w) («z'» := z')
      firstPastPairCoarseTargetShape_heq firstPastPairCoarseTargetRefinement_heq hδ hz
      (coarseStagesEquiv T D_w S_w δ_w z_w f)
    refine hf.symm.trans ((heq_of_eq hr).trans (heq_of_eq ?_))
    unfold firstPairStagesFlatSource firstPastPairCoarseTargetSection firstPastPairCoarseTargetRankCast
    rw [Representation.Equiv.symm_apply_apply]

end Langlands.Shahidi
