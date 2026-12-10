import Langlands.Representation.NormalizedIntertwining.PermutedDataTransport
import Langlands.Representation.Shahidi.LeviJacquetStagesFlatIntegral

/-! # Section transport for adjacent Jacquet integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Parabolic

open GeneralLinear Geometric NormalizedIntertwining

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  {N : ℕ} (D : BlockShape N) (S : BlockRefinement D)
  (δ : ∀ i, Blocks.{uF, uV} T (S i))
  (z : ∀ i, Fin (S i).length → ℂ)

set_option maxHeartbeats 1000000 in
/-- The ordered flat cast preserves the section under identification of the
flattened shape and its twisted factors. -/
theorem coarseStagesOrderedCast_heq
    {Q : BlockShape N} (hQ : D.flatten S = Q)
    (τ : Blocks.{uF, uV} T Q)
    (hτ : HEq (flattenedSmoothFamily F T D S
      (fun i => twistedBlocks T (S i) (δ i) (z i))) τ)
    (f : induced T (D.flatten S) (flattenedSmoothFamily F T D S δ)
      (flatParameter D S z)) :
    letI := T.topology
    HEq (coarseStagesOrderedCast F T D S δ z hQ τ hτ f) f := by
  let := T.topology
  subst Q
  obtain rfl := eq_of_heq hτ
  rfl

end Langlands.Parabolic

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

set_option maxHeartbeats 1000000 in
/-- The rank cast preserves the entries of a flat section. -/
theorem coarseStagesFlatRankCast_heq
    {N N' : ℕ} (h : N = N') {D : BlockShape N} {D' : BlockShape N'}
    {R : BlockRefinement D} {R' : BlockRefinement D'}
    {δ : ∀ i, Blocks.{uF, uV} T (R i)} {δ' : ∀ i, Blocks.{uF, uV} T (R' i)}
    {z : ∀ i, Fin (R i).length → ℂ} {z' : ∀ i, Fin (R' i).length → ℂ}
    (hD : HEq D D') (hR : HEq R R') (hδ : HEq δ δ') (hz : HEq z z')
    (f : induced T (D.flatten R) (flattenedSmoothFamily F T D R δ)
      (flatParameter D R z)) :
    letI := T.topology
    HEq (coarseStagesFlatRankCast T h hD hR hδ hz f) f := by
  let := T.topology
  subst N'
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hz
  rfl

/-- Inverse transport of a section across equal inducing data preserves the section. -/
theorem inducedCast_symm_heq {N : ℕ} {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t) (f : induced T D τ t) :
    letI := T.topology
    HEq ((inducedCast T h hρ hst).symm f) f := by
  let := T.topology
  exact (inducedCast_heq T h hρ hst _).symm.trans
    (heq_of_eq ((inducedCast T h hρ hst).apply_symm_apply f))

end Langlands.NormalizedIntertwining

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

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

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => firstPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
local notation "z" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "δ_f" => flattenedSmoothFamily F T D S δ
local notation "z_f" => flatParameter D S z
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

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a + 1 + b) (n := c)
    («π₁» := twoBlockInduced F a b (τ₁).representation (τ₂).representation)
    («π₂» := (τ₃).representation)
    (firstPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option maxHeartbeats 1400000 in
/-- The raw flat section obtained from the ordered nested source of the first swap. -/
def firstPairStagesFlatSource (f : type_of% (P 0)) :
    type_of% (coarseStagesEquiv T D S δ z 0) := by
  with_reducible_and_instances exact coarseStagesEquiv T D S δ z ((P).symm f)

set_option maxHeartbeats 1400000 in
/-- The raw and ordered flat sources represent the same section. -/
theorem firstPairStagesFlatSource_heq (f : type_of% (P 0)) :
    (by
      with_reducible_and_instances
        exact HEq (firstPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f)
          (firstPairStagesFlatSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f)
    : Prop) := by
  unfold firstPairStagesFlatten firstPairStagesFlatSource firstPairStagesFlatCast
  with_reducible_and_instances exact coarseStagesOrderedCast_heq F T D S δ z _ _ _ _

set_option maxHeartbeats 2200000 in
/-- The ordered flat target of the first swap represents the raw permuted section. -/
theorem firstPairStagesFlatTarget_heq
    (g : induced T (permutedShape ((D).flatten S) w_f) (permutedBlocks w_f δ_f)
      (permutedParameter w_f z_f)) :
    HEq (firstPairStagesFlatTarget.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ g) g := by
  let v := (K).symm g
  let x := by with_reducible_and_instances exact E_rank v
  have hv : HEq v g := by
    change HEq ((K).symm g) g
    unfold blockDiagonalTargetCast
    exact inducedCast_symm_heq T _ _ _ _
  have hx := by
    with_reducible_and_instances
      exact coarseStagesFlatRankCast_heq.{uF, max uF uV} T (firstPairSwapRank a b c)
        (firstPairSwapOuter_heq (a := a) (b := b) (c := c))
        (firstPairSwapRefinement_heq (a := a) (b := b) (c := c))
        (firstPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
        (firstPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) v
  have hy : HEq (E_tgt x) x := by
    unfold firstPairStagesFlatCast
    with_reducible_and_instances exact coarseStagesOrderedCast_heq F T _ _ _ _ _ _ _ x
  dsimp only [x] at hy
  unfold firstPairSwapFlatRankCast at hy
  have hg := hy.trans (hx.trans hv)
  dsimp only [v] at hg
  unfold firstPairStagesFlatTarget firstPairSwapFlatRankCast
  with_reducible_and_instances exact hg

end FirstPair

section LastPair

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => lastPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_f" => blockDiagonalPermutation D S w

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
local notation "z" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "δ_f" => flattenedSmoothFamily F T D S δ
local notation "z_f" => flatParameter D S z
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

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" =>
  zeroTwistPairProductEquiv.{uF, max uF uV} F (m := a) (n := b + 1 + c)
    («π₁» := (τ₁).representation)
    («π₂» := twoBlockInduced F b c (τ₂).representation (τ₃).representation)
    (lastPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option maxHeartbeats 1400000 in
/-- The raw flat section obtained from the ordered nested source of the last swap. -/
def lastPairStagesFlatSource (f : type_of% (P 0)) :
    type_of% (coarseStagesEquiv T D S δ z 0) := by
  with_reducible_and_instances exact coarseStagesEquiv T D S δ z ((P).symm f)

set_option maxHeartbeats 1400000 in
/-- The raw and ordered flat sources represent the same section. -/
theorem lastPairStagesFlatSource_heq (f : type_of% (P 0)) :
    (by
      with_reducible_and_instances
        exact HEq (lastPairStagesFlatten.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f)
          (lastPairStagesFlatSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f)
    : Prop) := by
  unfold lastPairStagesFlatten lastPairStagesFlatSource lastPairStagesFlatCast
  with_reducible_and_instances exact coarseStagesOrderedCast_heq F T D S δ z _ _ _ _

set_option maxHeartbeats 2200000 in
/-- The ordered flat target of the last swap represents the raw permuted section. -/
theorem lastPairStagesFlatTarget_heq
    (g : induced T (permutedShape ((D).flatten S) w_f) (permutedBlocks w_f δ_f)
      (permutedParameter w_f z_f)) :
    HEq (lastPairStagesFlatTarget.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ g) g := by
  let v := (K).symm g
  let x := by with_reducible_and_instances exact E_rank v
  have hv : HEq v g := by
    change HEq ((K).symm g) g
    unfold blockDiagonalTargetCast
    exact inducedCast_symm_heq T _ _ _ _
  have hx := by
    with_reducible_and_instances
      exact coarseStagesFlatRankCast_heq.{uF, max uF uV} T (lastPairSwapRank a b c)
        (lastPairSwapOuter_heq (a := a) (b := b) (c := c))
        (lastPairSwapRefinement_heq (a := a) (b := b) (c := c))
        (lastPairSwapBlocks_heq.{uF, uV} F T σ₁ σ₂ σ₃)
        (lastPairSwapParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃) v
  have hy : HEq (E_tgt x) x := by
    unfold lastPairStagesFlatCast
    with_reducible_and_instances exact coarseStagesOrderedCast_heq F T _ _ _ _ _ _ _ x
  dsimp only [x] at hy
  unfold lastPairSwapFlatRankCast at hy
  have hg := hy.trans (hx.trans hv)
  dsimp only [v] at hg
  unfold lastPairStagesFlatTarget lastPairSwapFlatRankCast
  with_reducible_and_instances exact hg

end LastPair

end Langlands.Shahidi
