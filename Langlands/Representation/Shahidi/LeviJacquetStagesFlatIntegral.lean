import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetStagesOrderedSwap

/-! # Flat integrals for the ordered adjacent swaps -/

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
open private firstPairSwapOuter_heq firstPairSwapRefinement_heq
  firstPairSwapBlocks_heq firstPairSwapParameters_heq
  from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTarget
open private lastPairSwapOuter_heq lastPairSwapRefinement_heq
  lastPairSwapBlocks_heq lastPairSwapParameters_heq
  from Langlands.Representation.Shahidi.LeviJacquetFlatLastSwapTarget

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃

section FirstPair

local notation "D" => twoBlockShape (a + 1 + b) c
local notation "S" => rightRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => firstPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_f" => blockDiagonalPermutation D S w
local notation "S_w" => blockDiagonalRefinement D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => firstPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
local notation "z" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z_w" => (fun i => permutedParameter (w i) (z i))
local notation "δ_f" => flattenedSmoothFamily F T D S δ
local notation "z_f" => flatParameter D S z
local notation "Y" => innerBlocks T D S δ z
local notation "Y_w" => innerBlocks T D S_w δ_w z_w
local notation "K" => blockDiagonalTargetCast T D S δ w z

set_option hygiene false in
set_option quotPrecheck false in
local notation "E_src" =>
  firstPairStagesFlatCast.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "E_tgt" =>
  firstPairStagesFlatCast.{uF, uV} F T (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "E_rank" =>
  firstPairSwapFlatRankCast.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 2200000 in
/-- Transport the raw flat target of the first adjacent integral to the
ordered twisted family \(B,A,C\). -/
def firstPairStagesFlatTarget
    (g : induced T (permutedShape ((D).flatten S) w_f) (permutedBlocks w_f δ_f)
      (permutedParameter w_f z_f)) : type_of% (E_tgt 0) := by
  with_reducible_and_instances exact E_tgt (E_rank ((K).symm g))

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a + 1 + b) (n := c)
    («π₁» := twoBlockInduced F a b (τ₁).representation (τ₂).representation)
    («π₂» := (τ₃).representation)
    (firstPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option maxHeartbeats 1000000 in
/-- Flatten an ordered section of \((AB)C\) via the zero-twist stage model. -/
def firstPairStagesFlatten (f : type_of% (P 0)) : type_of% (E_src 0) := by
  with_reducible_and_instances exact E_src (coarseStagesEquiv T D S δ z ((P).symm f))

set_option maxHeartbeats 1000000 in
/-- Flattening a section identified with the ordered product is the coarse
stage map followed by the ordered flat cast. -/
theorem firstPairStagesFlatten_apply (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact firstPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ (P f) =
          E_src (coarseStagesEquiv T D S δ z f)
    : Prop) := by
  unfold firstPairStagesFlatten
  rw [Representation.Equiv.symm_apply_apply]

set_option hygiene false in
set_option quotPrecheck false in
local notation "L_tgt" => firstPairStagesFlatten.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "K_src" =>
  firstPairSwapSourceRankCast.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "X" =>
  firstPairStagesFlatTarget.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃

variable (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "M" =>
  firstPairStagesOrderedSwap.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ U

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 3000 in
/-- Applying the flat signed integral to a section in stages gives the
flattening of the ordered first swap. -/
theorem firstPairStagesFlatIntegral
    (ν : AdditiveHaarMeasure F.Carrier) [SigmaFinite ν.measure]
    (hδ : ∀ i j, (δ i j).IsAdmissible)
    (hU : FirstPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ U)
    (A : InducedMap T ((D).flatten S) δ_f z_f (permutedBlocks w_f δ_f)
      (permutedParameter w_f z_f))
    (hA : IsIntertwiningIntegral («T» := T) (B := (D).flatten S) ν.measure w_f δ_f z_f A)
    (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact X (A (coarseStagesEquiv T D S δ z f)) = L_tgt (M (P f))
    : Prop) := by
  have hF : BorelSpace F.Carrier := ⟨rfl⟩
  let g := by
    with_reducible_and_instances
      exact inducedBlockMap («T» := T) (B := D) (π := Y) (π' := Y_w) U 0 f
  let v := coarseStagesEquiv T D S_w δ_w z_w g
  have hA' := by
    with_reducible_and_instances
      exact blockDiagonal_integral_inStages.{uF, max uF uV} T D S δ w hF ν.measure z hδ U hU A hA f
  have h1 := congrArg (fun x => X x) hA'
  have h2 := by
    with_reducible_and_instances
      exact congrArg (fun x => E_tgt (E_rank x)) (Representation.Equiv.symm_apply_apply K v)
  have hr := coarseStagesRankCast_coarseStagesEquiv.{uF, max uF uV} T (firstPairSwapRank a b c)
    (firstPairSwapOuter_heq (a := a) (b := b) (c := c))
    (firstPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (firstPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (firstPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) g
  have h3 := congrArg (fun x => E_tgt x) hr
  have h4 := firstPairStagesToNested_inducedBlockMap.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ U ν hU f
  have h5 := firstPairStagesFlatten_apply.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ (K_src g)
  have h6 := congrArg (fun x => L_tgt x) h4
  unfold firstPairStagesFlatTarget at h1 ⊢
  unfold firstPairSwapFlatRankCast at h1 h2 ⊢
  unfold firstPairSwapSourceRankCast at h5 h6
  with_reducible_and_instances
    exact h1.trans (h2.trans (h3.trans (h5.symm.trans h6)))

end FirstPair

section LastPair

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => lastPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_f" => blockDiagonalPermutation D S w
local notation "S_w" => blockDiagonalRefinement D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
local notation "z" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z_w" => (fun i => permutedParameter (w i) (z i))
local notation "δ_f" => flattenedSmoothFamily F T D S δ
local notation "z_f" => flatParameter D S z
local notation "Y" => innerBlocks T D S δ z
local notation "Y_w" => innerBlocks T D S_w δ_w z_w
local notation "K" => blockDiagonalTargetCast T D S δ w z

set_option hygiene false in
set_option quotPrecheck false in
local notation "E_src" =>
  lastPairStagesFlatCast.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "E_tgt" =>
  lastPairStagesFlatCast.{uF, uV} F T (a := a) (b := c) (c := b) σ₁ σ₃ σ₂ s₁ s₃ s₂
set_option hygiene false in
set_option quotPrecheck false in
local notation "E_rank" =>
  lastPairSwapFlatRankCast.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 2200000 in
/-- Transport the raw flat target of the last adjacent integral to the
ordered twisted family \(A,C,B\). -/
def lastPairStagesFlatTarget
    (g : induced T (permutedShape ((D).flatten S) w_f) (permutedBlocks w_f δ_f)
      (permutedParameter w_f z_f)) : type_of% (E_tgt 0) := by
  with_reducible_and_instances exact E_tgt (E_rank ((K).symm g))

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a) (n := b + 1 + c)
    («π₁» := (τ₁).representation)
    («π₂» := twoBlockInduced F b c (τ₂).representation (τ₃).representation)
    (lastPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option maxHeartbeats 1000000 in
/-- Flatten an ordered section of \(A(BC)\) via the zero-twist stage model. -/
def lastPairStagesFlatten (f : type_of% (P 0)) : type_of% (E_src 0) := by
  with_reducible_and_instances exact E_src (coarseStagesEquiv T D S δ z ((P).symm f))

set_option maxHeartbeats 1000000 in
/-- Flattening a section identified with the ordered product is the coarse
stage map followed by the ordered flat cast. -/
theorem lastPairStagesFlatten_apply (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact lastPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ (P f) =
          E_src (coarseStagesEquiv T D S δ z f)
    : Prop) := by
  unfold lastPairStagesFlatten
  rw [Representation.Equiv.symm_apply_apply]

set_option hygiene false in
set_option quotPrecheck false in
local notation "L_tgt" => lastPairStagesFlatten.{uF, uV} F σ₁ σ₃ σ₂ s₁ s₃ s₂
set_option hygiene false in
set_option quotPrecheck false in
local notation "K_src" =>
  lastPairSwapSourceRankCast.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "X" =>
  lastPairStagesFlatTarget.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃

variable (V : LastPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "M" =>
  lastPairStagesOrderedSwap.{uF, uV} F (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ V

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 3000 in
/-- Applying the flat signed integral to a section in stages gives the
flattening of the ordered last swap. -/
theorem lastPairStagesFlatIntegral
    (ν : AdditiveHaarMeasure F.Carrier) [SigmaFinite ν.measure]
    (hδ : ∀ i j, (δ i j).IsAdmissible)
    (hV : LastPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ V)
    (A : InducedMap T ((D).flatten S) δ_f z_f (permutedBlocks w_f δ_f)
      (permutedParameter w_f z_f))
    (hA : IsIntertwiningIntegral («T» := T) (B := (D).flatten S) ν.measure w_f δ_f z_f A)
    (f : induced T D Y 0) :
    (by
      with_reducible_and_instances
        exact X (A (coarseStagesEquiv T D S δ z f)) = L_tgt (M (P f))
    : Prop) := by
  have hF : BorelSpace F.Carrier := ⟨rfl⟩
  let g := by
    with_reducible_and_instances
      exact inducedBlockMap («T» := T) (B := D) (π := Y) (π' := Y_w) V 0 f
  let v := coarseStagesEquiv T D S_w δ_w z_w g
  have hA' := by
    with_reducible_and_instances
      exact blockDiagonal_integral_inStages.{uF, max uF uV} T D S δ w hF ν.measure z hδ V hV A hA f
  have h1 := congrArg (fun x => X x) hA'
  have h2 := by
    with_reducible_and_instances
      exact congrArg (fun x => E_tgt (E_rank x)) (Representation.Equiv.symm_apply_apply K v)
  have hr := coarseStagesRankCast_coarseStagesEquiv.{uF, max uF uV} T (lastPairSwapRank a b c)
    (lastPairSwapOuter_heq (a := a) (b := b) (c := c))
    (lastPairSwapRefinement_heq (a := a) (b := b) (c := c))
    (lastPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
    (lastPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) g
  have h3 := congrArg (fun x => E_tgt x) hr
  have h4 := lastPairStagesToNested_inducedBlockMap.{uF, uV} F (a := a) (b := b) (c := c)
    σ₁ σ₂ σ₃ s₁ s₂ s₃ V ν hV f
  have h5 := lastPairStagesFlatten_apply.{uF, uV} F σ₁ σ₃ σ₂ s₁ s₃ s₂ (K_src g)
  have h6 := congrArg (fun x => L_tgt x) h4
  unfold lastPairStagesFlatTarget at h1 ⊢
  unfold lastPairSwapFlatRankCast at h1 h2 ⊢
  unfold lastPairSwapSourceRankCast at h5 h6
  with_reducible_and_instances
    exact h1.trans (h2.trans (h3.trans (h5.symm.trans h6)))

end LastPair

end Langlands.Shahidi
