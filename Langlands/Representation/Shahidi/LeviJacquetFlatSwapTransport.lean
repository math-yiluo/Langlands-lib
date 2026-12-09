import Langlands.Representation.Shahidi.OrderedCoarseStagesComparison
import Langlands.Representation.Shahidi.ThreeBlockSwapPermutations
import Langlands.Representation.Shahidi.JacquetSwapFactorMaps
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalTransport

/-!
# Induction in stages for adjacent swaps of three blocks
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV

section FirstPair

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  {a b c : ℕ}

local notation "A[" x "]" => Nat.succ x
local notation "D_L" => twoBlockShape (a + 1 + b) c
local notation "R" => rightRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "B_L" => threeBlocksRight (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "e" => rightLabelEquiv (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "he" => rightLabelEquiv_size (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "heIndex" => rightLabelEquiv_index (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

variable (σ₁ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ
    (GeneralLinear (A[a]) F.Carrier))
  (σ₂ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ
    (GeneralLinear (A[b]) F.Carrier))
  (σ₃ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ
    (GeneralLinear (A[c]) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

/-- In the refinement of \((AB)C\), the two inner families are the first
pair and the last singleton. -/
def firstPairStagesBlocks : ∀ i, Blocks.{uF, max uF uV} T (R i) :=
  Fin.cases (motive := fun i : Fin 2 => Blocks.{uF, max uF uV} T (R i))
    (pairSmoothFamily T σ₁ σ₂) (Fin.cases (fun _ => σ₃) finZeroElim)

/-- The inner parameters in the refinement of \((AB)C\). -/
def firstPairStagesParameters : ∀ i, Fin (R i).length → ℂ :=
  Fin.cases (motive := fun i : Fin 2 => Fin (R i).length → ℂ)
    ![s₁, s₂] (Fin.cases (fun _ => s₃) finZeroElim)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => firstPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "C" => (fun i => twistedBlocks T (R i) (δ i) (u i))

private abbrev factorTwist {d : ℕ}
    (σ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier))
    (s : ℂ) : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier) :=
  letI := T.topology
  SmoothRep.twist (T.determinantComplexPower d s) (T.isOpen_ker_determinantComplexPower d s) σ

local notation "τ₁" => factorTwist F T σ₁ s₁
local notation "τ₂" => factorTwist F T σ₂ s₂
local notation "τ₃" => factorTwist F T σ₃ s₃
local notation "τ" => threeBlockSmoothFamily τ₁ τ₂ τ₃
local notation "τ₁₂" => PadicField.TopologicalData.normalizedProductInduced T
  (twoBlocks (A[a]) (A[b]) (Nat.succ_pos a) (Nat.succ_pos b))
  (pairFamily (SmoothRep.representation τ₁) (SmoothRep.representation τ₂))
local notation "M_L" => pairFamily τ₁₂ (SmoothRep.representation τ₃)
local notation "hQ" => flatten_rightRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)

set_option maxHeartbeats 1400000 in
private theorem firstPairStagesFlatFamily_heq :
    letI := T.topology
    HEq (flattenedSmoothFamily F T D_L R C) (τ : Blocks.{uF, max uF uV} T B_L) := by
  let := T.topology
  apply blocks_heq_of_cast T hQ
  intro i
  fin_cases i <;> rfl

private theorem firstPairStagesInnerFamily_eq (i : Fin 2) :
    letI := T.topology
    orderedRefinementInnerFamily F T (B := B_L) (D := D_L) R e he τ i = C i := by
  let := T.topology
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "hC" => firstPairStagesInnerFamily_eq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2200000 in
/-- Identify the inner inductions with the literal twisted pair product and
the twisted singleton, respectively. -/
def firstPairStagesFactors :
    letI := T.topology
    ∀ i : Fin 2, (innerBlocks T D_L R δ u i).representation.Equiv (M_L i) :=
  letI := T.topology
  fun i => equivTrans (equivSymm (T.normalizedProductInductionFamilyEqEquiv (R i) (hC i)))
    (leftNestedFactorEquiv.{uF, uV} F T τ₁ τ₂ τ₃ i)

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => firstPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2600000 in
private theorem leftNestedToFlat_eq_ordered :
    letI := T.topology
    leftNestedToFlat.{uF, uV} F T τ₁ τ₂ τ₃ =
      orderedNestedToFlatWithFactors.{uF, max uF uV, max uF uV}
        F T (B := B_L) (D := D_L) R e he τ heIndex M_L
        (fun i => equivTrans (T.normalizedProductInductionFamilyEqEquiv (R i) (hC i)) (P i)) := by
  let := T.topology
  with_reducible_and_instances
    refine (leftNestedToFlat_eq_withFactors.{uF, uV} F T τ₁ τ₂ τ₃).trans ?_
  apply congrArg (orderedNestedToFlatWithFactors.{uF, max uF uV, max uF uV}
    F T (B := B_L) (D := D_L) R e he τ heIndex M_L)
  funext i
  apply Representation.Equiv.ext
  funext x
  let E := T.normalizedProductInductionFamilyEqEquiv (R i) (hC i)
  let J := leftNestedFactorEquiv.{uF, uV} F T τ₁ τ₂ τ₃ i
  change J x = J (E.symm (E x))
  rw [Representation.Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2200000 in
/-- Remove the zero outer twist and use the explicit pair and singleton
identifications. -/
def firstPairStagesToNested (f : induced T D_L (innerBlocks T D_L R δ u) 0) :=
  letI := T.topology
  T.normalizedProductInducedEquiv D_L P
    (T.normalizedProductInducedEquiv D_L (zeroTwistEquiv T (innerBlocks T D_L R δ u)) f)

/-- Identify the flat source with the ordered twisted family \(A,B,C\). -/
def firstPairStagesFlatCast :
    letI := T.topology
    (induced T ((D_L).flatten R) (flattenedSmoothFamily F T D_L R δ)
      (flatParameter D_L R u)).representation.Equiv
      (T.normalizedProductInduced B_L (fun i => (τ i).representation)) :=
  letI := T.topology
  coarseStagesOrderedCast F T D_L R δ u hQ τ
    (firstPairStagesFlatFamily_heq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1800000 in
/-- On the bracketing \((AB)C\), the coarse stage map agrees with the map
used to flatten the nested Jacquet section. -/
theorem firstPairStagesFlatCast_coarseStagesEquiv
    (f : induced T D_L (innerBlocks T D_L R δ u) 0) :
    letI := T.topology
    firstPairStagesFlatCast.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
        (coarseStagesEquiv T D_L R δ u f) =
      leftNestedToFlat.{uF, uV} F T τ₁ τ₂ τ₃
        (firstPairStagesToNested.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f) := by
  let := T.topology
  have hl := heq_of_eq (flattenBlockEquiv_rightRefinement (A[a]) (A[b]) (A[c])
    (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c))
  have h := coarseStagesOrderedCast_coarseStagesEquiv_withFactors.{uF, max uF uV, max uF uV}
    F T D_L R δ u hQ e hl he heIndex τ
    (firstPairStagesFlatFamily_heq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃) hC M_L P f
  have h' := DFunLike.congr_fun
    (leftNestedToFlat_eq_ordered.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (firstPairStagesToNested.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f)
  unfold firstPairStagesFlatCast
  unfold firstPairStagesToNested at h' ⊢
  with_reducible_and_instances exact h.trans h'.symm

local notation "σ_swap" => firstPairSwapFamily (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_swap" => blockDiagonalPermutation D_L R σ_swap
local notation "R_swap" => blockDiagonalRefinement D_L R σ_swap
local notation "δ_swap" => (fun i => permutedBlocks (σ_swap i) (δ i))
local notation "u_swap" => (fun i => permutedParameter (σ_swap i) (u i))
local notation "δ_flat" => flattenedSmoothFamily F T D_L R δ
local notation "u_flat" => flatParameter D_L R u

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1800000 in
/-- The first adjacent signed integral on a flattened Jacquet section
is obtained by inducing the signed integrals of the pair and the singleton. -/
theorem firstPairStages_integral [MeasurableSpace F.Carrier]
    (hF : letI := T.topology; BorelSpace F.Carrier) (μ : MeasureTheory.Measure F.Carrier)
    [MeasureTheory.SigmaFinite μ]
    (hδ : letI := T.topology; ∀ i j, (δ i j).IsAdmissible)
    (A : ∀ i, InducedMap T (R i) (δ i) (u i) (δ_swap i) (u_swap i))
    (hA : ∀ i, IsIntertwiningIntegral μ (σ_swap i) (δ i) (u i) (A i))
    (Af : InducedMap T ((D_L).flatten R) δ_flat u_flat
      (permutedBlocks w_swap δ_flat) (permutedParameter w_swap u_flat))
    (hAf : IsIntertwiningIntegral μ w_swap δ_flat u_flat Af)
    (f : induced T D_L (innerBlocks T D_L R δ u) 0) :
    letI := T.topology
    Af ((firstPairStagesFlatCast.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃).symm
      (leftNestedToFlat.{uF, uV} F T τ₁ τ₂ τ₃
        (firstPairStagesToNested.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f))) =
      blockDiagonalTargetCast T D_L R δ σ_swap u
        (coarseStagesEquiv T D_L R_swap δ_swap u_swap
          (inducedBlockMap (B := D_L) (π := innerBlocks T D_L R δ u)
            (π' := innerBlocks T D_L R_swap δ_swap u_swap) A 0 f)) := by
  let := T.topology
  rw [← firstPairStagesFlatCast_coarseStagesEquiv.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ f,
    Representation.Equiv.symm_apply_apply]
  have h := blockDiagonal_integral_inStages.{uF, max uF uV} T D_L R δ σ_swap
    hF μ u hδ A hA Af hAf f
  with_reducible_and_instances exact h

end FirstPair

end Langlands.Shahidi
