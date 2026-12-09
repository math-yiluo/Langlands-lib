import Langlands.Representation.Shahidi.JacquetThreeBlockRegrouping

/-!
# Factor identifications for adjacent swaps of three blocks

The pair and singleton equivalences identify the ordered inner inductions with
literal factors in each bracketing. The resulting section maps agree with the
flattenings in `JacquetThreeBlockRegrouping`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis Parabolic
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData) {a b c : ℕ}

local notation "A[" x "]" => Nat.succ x

variable (σ₁ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[a]) F.Carrier))
  (σ₂ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[b]) F.Carrier))
  (σ₃ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[c]) F.Carrier))

local notation "π₁" => σ₁.representation
local notation "π₂" => σ₂.representation
local notation "π₃" => σ₃.representation
local notation "π₁₂" => PadicField.TopologicalData.normalizedProductInduced
  T (twoBlocks (A[a]) (A[b]) (Nat.succ_pos a) (Nat.succ_pos b)) (pairFamily π₁ π₂)
local notation "π₂₃" => PadicField.TopologicalData.normalizedProductInduced
  T (twoBlocks (A[b]) (A[c]) (Nat.succ_pos b) (Nat.succ_pos c)) (pairFamily π₂ π₃)
local notation "B_L" => threeBlocksRight (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "B_R" => threeBlocks (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "D_L" => twoBlockShape (a + 1 + b) c
local notation "D_R" => twoBlockShape a (b + 1 + c)
local notation "S_L" => rightRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S_R" => leftRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "e_L" => rightLabelEquiv (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "e_R" => leftLabelEquiv (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "h_L" => rightLabelEquiv_size (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "h_R" => leftLabelEquiv_size (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "hc_L" => rightLabelEquiv_index (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "hc_R" => leftLabelEquiv_index (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "σ₀" => threeBlockSmoothFamily σ₁ σ₂ σ₃

open private leftFactorEquivType leftFactorEquiv leftPairEquiv leftSingletonEquiv
  rightFactorEquivType rightFactorEquiv rightSingletonEquiv rightPairEquiv
  from Langlands.Representation.Shahidi.JacquetThreeBlockRegrouping

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- Identify the first slot of `(AB)C` with the normalized pair product. -/
def leftNestedPairFactor :
    leftFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ 0 :=
  leftPairEquiv.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- Identify the second slot of `(AB)C` by one-block evaluation. -/
def leftNestedSingletonFactor :
    leftFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ 1 :=
  leftSingletonEquiv.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- Identify the first slot of `A(BC)` by one-block evaluation. -/
def rightNestedSingletonFactor :
    rightFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ 0 :=
  rightSingletonEquiv.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- Identify the second slot of `A(BC)` with the normalized pair product. -/
def rightNestedPairFactor :
    rightFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ 1 :=
  rightPairEquiv.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 800000 in
/-- The pair and singleton factor equivalences for `(AB)C` in their outer order. -/
abbrev leftNestedFactorEquiv :
    letI := T.topology
    ∀ i : Fin 2, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S_L i)).obj
        (orderedRefinementInnerFamily F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ i)).representation
      (pairFamily π₁₂ π₃ i) :=
  leftFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 800000 in
/-- The singleton and pair factor equivalences for `A(BC)` in their outer order. -/
abbrev rightNestedFactorEquiv :
    letI := T.topology
    ∀ i : Fin 2, Representation.Equiv
      ((T.normalizedProductInductionFunctor (S_R i)).obj
        (orderedRefinementInnerFamily F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ i)).representation
      (pairFamily π₁ π₂₃ i) :=
  rightFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃

section FlatteningComparison

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The factor maps for `(AB)C` give its ordered flattening. -/
theorem leftNestedToFlat_eq_withFactors :
    letI := T.topology
    (by
      with_reducible_and_instances
        exact leftNestedToFlat.{uF, uV} F T σ₁ σ₂ σ₃ =
          orderedNestedToFlatWithFactors.{uF, max uF uV, max uF uV} F T
            (B := B_L) (D := D_L) S_L e_L h_L σ₀ hc_L (pairFamily π₁₂ π₃)
            (leftNestedFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)) := by
  let := T.topology
  unfold leftNestedToFlat leftNestedFactorEquiv
  rfl

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The factor maps for `A(BC)` give its ordered flattening. -/
theorem rightNestedToFlat_eq_withFactors :
    letI := T.topology
    (by
      with_reducible_and_instances
        exact rightNestedToFlat.{uF, uV} F T σ₁ σ₂ σ₃ =
          orderedNestedToFlatWithFactors.{uF, max uF uV, max uF uV} F T
            (B := B_R) (D := D_R) S_R e_R h_R σ₀ hc_R (pairFamily π₁ π₂₃)
            (rightNestedFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)) := by
  let := T.topology
  unfold rightNestedToFlat rightNestedFactorEquiv
  rfl

end FlatteningComparison

end Langlands.Shahidi
