import Langlands.Representation.Shahidi.LeviJacquetFlatLastSwap
import Langlands.Representation.Shahidi.LeviJacquetFlatSwapTarget

/-!
# Rank transport of the last adjacent target
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV

section LastPair

variable {a b c : ℕ}

local notation "A[" x "]" => Nat.succ x
local notation "D_R" => twoBlockShape a (b + 1 + c)
local notation "D_R'" => twoBlockShape a (c + 1 + b)
local notation "R" => leftRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "R'" => leftRefinement (A[a]) (A[c]) (A[b])
  (Nat.succ_pos a) (Nat.succ_pos c) (Nat.succ_pos b)
local notation "w" => lastPairSwapFamily (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "R_w" => blockDiagonalRefinement D_R R w

/-- The ambient rank cast after exchanging the two trailing factors. -/
theorem lastPairSwapRank (a b c : ℕ) :
    A[a] + (A[b] + A[c]) = A[a] + (A[c] + A[b]) :=
  congrArg (A[a] + ·) (Nat.add_comm (A[b]) (A[c]))

private theorem lastPairSwapOuter_heq : HEq D_R D_R' := by
  apply shape_heq_of_rankCast (lastPairSwapRank a b c)
  refine BlockShape.ext_of_size rfl ?_
  intro i
  fin_cases i
  · rfl
  · exact Nat.add_comm (A[b]) (A[c])

private theorem lastPairSwapInner_heq (i : Fin 2) : HEq (R_w i) (R' i) := by
  fin_cases i
  · apply heq_of_eq
    refine BlockShape.ext_of_size rfl ?_
    intro j
    fin_cases j
    rfl
  · apply shape_heq_of_rankCast (Nat.add_comm (A[b]) (A[c]))
    refine BlockShape.ext_of_size rfl ?_
    intro j
    fin_cases j <;> rfl

private theorem lastPairSwapRefinement_heq : HEq R_w R' :=
  refinement_heq_of_cast (lastPairSwapRank a b c) lastPairSwapOuter_heq rfl
    lastPairSwapInner_heq

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  (σ₁ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[a]) F.Carrier))
  (σ₂ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[b]) F.Carrier))
  (σ₃ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[c]) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ'" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₃ σ₂
local notation "δ_w" => (fun i => permutedBlocks (w i) (δ i))
local notation "z" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "z'" => lastPairStagesParameters (a := a) (b := c) (c := b) s₁ s₃ s₂
local notation "z_w" => (fun i => permutedParameter (w i) (z i))

set_option maxHeartbeats 1200000 in
private theorem lastPairSwapBlocks_heq : HEq δ_w δ' := by
  apply refinedFamily_heq_of_cast (fun B => Blocks.{uF, max uF uV} T B) (lastPairSwapRank a b c)
    lastPairSwapOuter_heq lastPairSwapRefinement_heq rfl
  intro i
  fin_cases i
  · apply blocks_heq_of_rankCast T (rfl : A[a] = A[a])
      (lastPairSwapInner_heq (a := a) (b := b) (c := c) 0) rfl
    intro j
    fin_cases j
    rfl
  · apply blocks_heq_of_rankCast T (Nat.add_comm (A[b]) (A[c]))
      (lastPairSwapInner_heq (a := a) (b := b) (c := c) 1) rfl
    intro j
    fin_cases j <;> rfl

private theorem lastPairSwapParameters_heq : HEq z_w z' := by
  apply refinedFamily_heq_of_cast (fun B => Fin B.length → ℂ) (lastPairSwapRank a b c)
    lastPairSwapOuter_heq lastPairSwapRefinement_heq rfl
  intro i
  fin_cases i <;> apply heq_of_eq <;> funext j <;> fin_cases j <;> rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "hδ" => lastPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃
local notation "hz" => lastPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃

set_option maxHeartbeats 1300000 in
/-- Transport the coarse swapped data to the bracketing \(A(CB)\). -/
def lastPairSwapSourceRankCast :=
  coarseStagesSourceRankCast.{uF, max uF uV} T (lastPairSwapRank a b c)
    lastPairSwapOuter_heq lastPairSwapRefinement_heq hδ hz

set_option maxHeartbeats 1300000 in
/-- Transport the flat swapped data in stages to the flat realization of \(A(CB)\). -/
def lastPairSwapFlatRankCast :=
  coarseStagesFlatRankCast.{uF, max uF uV} T (lastPairSwapRank a b c)
    lastPairSwapOuter_heq lastPairSwapRefinement_heq hδ hz

private abbrev twistFactor {d : ℕ}
    (σ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier))
    (s : ℂ) : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier) :=
  letI := T.topology
  SmoothRep.twist (T.determinantComplexPower d s) (T.isOpen_ker_determinantComplexPower d s) σ

set_option hygiene false in
set_option quotPrecheck false in
local notation "E₁" => lastPairSwapSourceRankCast.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "E₂" => lastPairSwapFlatRankCast.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "K" => lastPairStagesFlatCast.{uF, uV} F T σ₁ σ₃ σ₂ s₁ s₃ s₂

set_option maxHeartbeats 1800000 in
/-- The last adjacent target in stages is the ordered Jacquet section
for \(A,C,B\) after entry-preserving rank transport. -/
theorem lastPairSwapTargetStages
    (f : induced T D_R (innerBlocks T D_R R_w δ_w z_w) 0) :
    letI := T.topology
    (by
      with_reducible_and_instances
        exact K (E₂ (coarseStagesEquiv T D_R R_w δ_w z_w f)) =
          rightNestedToFlat.{uF, uV} F T (twistFactor F T σ₁ s₁) (twistFactor F T σ₃ s₃)
            (twistFactor F T σ₂ s₂)
            (lastPairStagesToNested.{uF, uV} F T σ₁ σ₃ σ₂ s₁ s₃ s₂ (E₁ f))
    : Prop) := by
  let := T.topology
  have hr := coarseStagesRankCast_coarseStagesEquiv.{uF, max uF uV} T (lastPairSwapRank a b c)
    lastPairSwapOuter_heq lastPairSwapRefinement_heq hδ hz f
  have hk := lastPairStagesFlatCast_coarseStagesEquiv.{uF, uV} F T σ₁ σ₃ σ₂ s₁ s₃ s₂ (E₁ f)
  unfold lastPairSwapFlatRankCast
  unfold lastPairSwapSourceRankCast at hk ⊢
  with_reducible_and_instances exact (congrArg (fun x => K x) hr).trans hk

end LastPair

end Langlands.Shahidi
