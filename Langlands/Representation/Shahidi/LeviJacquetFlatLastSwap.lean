import Langlands.Representation.Shahidi.OrderedCoarseStagesComparison
import Langlands.Representation.Shahidi.ThreeBlockSwapPermutations
import Langlands.Representation.Shahidi.JacquetSwapFactorMaps
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalTransport

/-!
# Induction in stages for the last adjacent swap
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV

section LastPair

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  {a b c : ℕ}

local notation "A[" x "]" => Nat.succ x
local notation "D_R" => twoBlockShape a (b + 1 + c)
local notation "R" => leftRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "B_R" => threeBlocks (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "e" => leftLabelEquiv (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "he" => leftLabelEquiv_size (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "heIndex" => leftLabelEquiv_index (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

variable (σ₁ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[a]) F.Carrier))
  (σ₂ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[b]) F.Carrier))
  (σ₃ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[c]) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

/-- In the refinement of \(A(BC)\), the two inner families are the first
singleton and the last pair. -/
def lastPairStagesBlocks : ∀ i, Blocks.{uF, max uF uV} T (R i) :=
  Fin.cases (motive := fun i : Fin 2 => Blocks.{uF, max uF uV} T (R i))
    (fun _ => σ₁) (Fin.cases (pairSmoothFamily T σ₂ σ₃) finZeroElim)

/-- The inner parameters in the refinement of \(A(BC)\). -/
def lastPairStagesParameters : ∀ i, Fin (R i).length → ℂ :=
  Fin.cases (motive := fun i : Fin 2 => Fin (R i).length → ℂ)
    (fun _ => s₁) (Fin.cases ![s₂, s₃] finZeroElim)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "C" => (fun i => twistedBlocks T (R i) (δ i) (u i))

private abbrev twistFactor {d : ℕ}
    (σ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier))
    (s : ℂ) : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier) :=
  letI := T.topology
  SmoothRep.twist (T.determinantComplexPower d s) (T.isOpen_ker_determinantComplexPower d s) σ

local notation "τ₁" => twistFactor F T σ₁ s₁
local notation "τ₂" => twistFactor F T σ₂ s₂
local notation "τ₃" => twistFactor F T σ₃ s₃
local notation "τ" => threeBlockSmoothFamily τ₁ τ₂ τ₃
local notation "τ₂₃" => PadicField.TopologicalData.normalizedProductInduced T
  (twoBlocks (A[b]) (A[c]) (Nat.succ_pos b) (Nat.succ_pos c))
  (pairFamily (SmoothRep.representation τ₂) (SmoothRep.representation τ₃))
local notation "M" => pairFamily (SmoothRep.representation τ₁) τ₂₃
local notation "hQ" => flatten_leftRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

set_option maxHeartbeats 1400000 in
private theorem lastPairStagesFlatFamily_heq :
    letI := T.topology
    HEq (flattenedSmoothFamily F T D_R R C) (τ : Blocks.{uF, max uF uV} T B_R) := by
  let := T.topology
  apply blocks_heq_of_cast T hQ
  intro i
  fin_cases i <;> rfl

private theorem lastPairStagesInnerFamily_eq (i : Fin 2) :
    letI := T.topology
    orderedRefinementInnerFamily F T (B := B_R) (D := D_R) R e he τ i = C i := by
  let := T.topology
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "hC" => lastPairStagesInnerFamily_eq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 2200000 in
/-- Identify the inner inductions with the literal twisted singleton and
twisted pair, respectively. -/
def lastPairStagesFactors :
    letI := T.topology
    ∀ i : Fin 2, (innerBlocks T D_R R δ u i).representation.Equiv (M i) :=
  letI := T.topology
  fun i => equivTrans (equivSymm (T.normalizedProductInductionFamilyEqEquiv (R i) (hC i)))
    (rightNestedFactorEquiv.{uF, uV} F T τ₁ τ₂ τ₃ i)

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => lastPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 2600000 in
private theorem rightNestedToFlat_eq_lastPairStages :
    letI := T.topology
    rightNestedToFlat.{uF, uV} F T τ₁ τ₂ τ₃ =
      orderedNestedToFlatWithFactors.{uF, max uF uV, max uF uV}
        F T (B := B_R) (D := D_R) R e he τ heIndex M
        (fun i => equivTrans (T.normalizedProductInductionFamilyEqEquiv (R i) (hC i)) (P i)) := by
  let := T.topology
  with_reducible_and_instances
    refine (rightNestedToFlat_eq_withFactors.{uF, uV} F T τ₁ τ₂ τ₃).trans ?_
  apply congrArg (orderedNestedToFlatWithFactors.{uF, max uF uV, max uF uV}
    F T (B := B_R) (D := D_R) R e he τ heIndex M)
  funext i
  apply Representation.Equiv.ext
  funext x
  let E := T.normalizedProductInductionFamilyEqEquiv (R i) (hC i)
  let J := rightNestedFactorEquiv.{uF, uV} F T τ₁ τ₂ τ₃ i
  change J x = J (E.symm (E x))
  rw [Representation.Equiv.symm_apply_apply]

set_option maxHeartbeats 2200000 in
/-- Remove the zero outer twist and identify the two outer inducing factors. -/
def lastPairStagesToNested (f : induced T D_R (innerBlocks T D_R R δ u) 0) :=
  letI := T.topology
  T.normalizedProductInducedEquiv D_R P
    (T.normalizedProductInducedEquiv D_R (zeroTwistEquiv T (innerBlocks T D_R R δ u)) f)

/-- Identify the flat source with the ordered twisted family \(A,B,C\). -/
def lastPairStagesFlatCast :
    letI := T.topology
    (induced T ((D_R).flatten R) (flattenedSmoothFamily F T D_R R δ)
      (flatParameter D_R R u)).representation.Equiv
      (T.normalizedProductInduced B_R (fun i => (τ i).representation)) :=
  letI := T.topology
  coarseStagesOrderedCast F T D_R R δ u hQ τ
    (lastPairStagesFlatFamily_heq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option maxHeartbeats 1800000 in
/-- On the bracketing \(A(BC)\), the coarse stage map agrees with the map
used to flatten the nested Jacquet section. -/
theorem lastPairStagesFlatCast_coarseStagesEquiv
    (f : induced T D_R (innerBlocks T D_R R δ u) 0) :
    letI := T.topology
    lastPairStagesFlatCast.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ (coarseStagesEquiv T D_R R δ u f) =
      rightNestedToFlat.{uF, uV} F T τ₁ τ₂ τ₃
        (lastPairStagesToNested.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f) := by
  let := T.topology
  have hl := heq_of_eq (flattenBlockEquiv_leftRefinement (A[a]) (A[b]) (A[c])
    (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c))
  have h := coarseStagesOrderedCast_coarseStagesEquiv_withFactors.{uF, max uF uV, max uF uV}
    F T D_R R δ u hQ e hl he heIndex τ
    (lastPairStagesFlatFamily_heq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃) hC M P f
  have h' := DFunLike.congr_fun
    (rightNestedToFlat_eq_lastPairStages.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (lastPairStagesToNested.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f)
  unfold lastPairStagesFlatCast
  unfold lastPairStagesToNested at h' ⊢
  with_reducible_and_instances exact h.trans h'.symm

local notation "σ_swap" => lastPairSwapFamily (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_swap" => blockDiagonalPermutation D_R R σ_swap
local notation "R_swap" => blockDiagonalRefinement D_R R σ_swap
local notation "δ_swap" => (fun i => permutedBlocks (σ_swap i) (δ i))
local notation "u_swap" => (fun i => permutedParameter (σ_swap i) (u i))
local notation "δ_flat" => flattenedSmoothFamily F T D_R R δ
local notation "u_flat" => flatParameter D_R R u

set_option maxHeartbeats 1800000 in
/-- The last adjacent signed integral on a flattened Jacquet section
is obtained by inducing the signed integrals of the singleton and the pair. -/
theorem lastPairStages_integral [MeasurableSpace F.Carrier]
    (hF : letI := T.topology; BorelSpace F.Carrier) (μ : MeasureTheory.Measure F.Carrier)
    [MeasureTheory.SigmaFinite μ]
    (hδ : letI := T.topology; ∀ i j, (δ i j).IsAdmissible)
    (A : ∀ i, InducedMap T (R i) (δ i) (u i) (δ_swap i) (u_swap i))
    (hA : ∀ i, IsIntertwiningIntegral μ (σ_swap i) (δ i) (u i) (A i))
    (Af : InducedMap T ((D_R).flatten R) δ_flat u_flat
      (permutedBlocks w_swap δ_flat) (permutedParameter w_swap u_flat))
    (hAf : IsIntertwiningIntegral μ w_swap δ_flat u_flat Af)
    (f : induced T D_R (innerBlocks T D_R R δ u) 0) :
    letI := T.topology
    Af ((lastPairStagesFlatCast.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃).symm
      (rightNestedToFlat.{uF, uV} F T τ₁ τ₂ τ₃
        (lastPairStagesToNested.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f))) =
      blockDiagonalTargetCast T D_R R δ σ_swap u
        (coarseStagesEquiv T D_R R_swap δ_swap u_swap
          (inducedBlockMap (B := D_R) (π := innerBlocks T D_R R δ u)
            (π' := innerBlocks T D_R R_swap δ_swap u_swap) A 0 f)) := by
  let := T.topology
  rw [← lastPairStagesFlatCast_coarseStagesEquiv.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f,
    Representation.Equiv.symm_apply_apply]
  have h := blockDiagonal_integral_inStages.{uF, max uF uV} T D_R R δ σ_swap
    hF μ u hδ A hA Af hAf f
  with_reducible_and_instances exact h

end LastPair

end Langlands.Shahidi
