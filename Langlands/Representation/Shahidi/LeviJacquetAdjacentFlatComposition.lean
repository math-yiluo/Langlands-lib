import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.Shahidi.LeviJacquetAdjacentIntegralTransport
import Langlands.Representation.Shahidi.LeviJacquetFlatSectionCasts
import Langlands.Representation.Shahidi.LeviJacquetRegroupingFlatSections

/-! # Composition of the adjacent flat Jacquet integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic Whittaker

universe uF uV

private theorem integralCocycle_apply
    {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (σ τ : Equiv.Perm (Fin B.length))
    (hlen : (permutationInversions B.length (τ * σ)).card =
      (permutationInversions B.length σ).card + (permutationInversions B.length τ).card)
    (s : Fin B.length → ℂ)
    (A₁ : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s))
    (A₂ : InducedMap F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ s) (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s)))
    (A₃ : InducedMap F.canonicalTopologicalData B π s (permutedBlocks (τ * σ) π)
      (permutedParameter (τ * σ) s))
    (f : induced F.canonicalTopologicalData B π s) :
    letI := F.canonicalTopologicalData.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsIntertwiningIntegral ν.val.measure σ π s A₁ →
    IsIntertwiningIntegral ν.val.measure (B := permutedShape B σ) τ (permutedBlocks σ π)
      (permutedParameter σ s) A₂ →
    IsIntertwiningIntegral ν.val.measure (τ * σ) π s A₃ →
    HEq (A₂ (A₁ f)) (A₃ f) := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro h₁ h₂ h₃
  have h := integralCocycle.{uF, uV} p F ψ ν N B π hπ σ τ hlen s A₁ A₂ A₃ h₁ h₂ h₃
  exact heq_of_eq (DFunLike.congr_fun h f)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a.succ F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b.succ F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear c.succ F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "D₁" => twoBlockShape (a + 1 + b) c
local notation "S₁" => rightRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "Q₁" => BlockShape.flatten D₁ S₁
local notation "w₁" => blockDiagonalPermutation D₁ S₁
  (firstPairSwapFamily a.succ b.succ c.succ (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c))

local notation "D₂" => twoBlockShape b (a + 1 + c)
local notation "S₂" => leftRefinement b.succ a.succ c.succ
  (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c)
local notation "Q₂" => BlockShape.flatten D₂ S₂
local notation "w₂" => blockDiagonalPermutation D₂ S₂
  (lastPairSwapFamily b.succ a.succ c.succ (Nat.succ_pos b) (Nat.succ_pos a) (Nat.succ_pos c))

set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ₁" =>
  firstPairStagesBlocks.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "ρ₂" =>
  lastPairStagesBlocks.{uF, uV} F T (a := b) (b := a) (c := c) σ₂ σ₁ σ₃
local notation "t₁" => firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "t₂" => lastPairStagesParameters (a := b) (b := a) (c := c) s₂ s₁ s₃

local notation "δ₁" => flattenedSmoothFamily F T D₁ S₁ ρ₁
local notation "δ₂" => flattenedSmoothFamily F T D₂ S₂ ρ₂
local notation "z₁" => flatParameter D₁ S₁ t₁
local notation "z₂" => flatParameter D₂ S₂ t₂

local notation "Q₁'" => permutedShape Q₁ w₁
local notation "δ₁'" => permutedBlocks (B := Q₁) w₁ δ₁
local notation "z₁'" => permutedParameter (B := Q₁) w₁ z₁

local notation "v" => firstPastPairSecondPermutation (a := a) (b := b) (c := c)

local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃

set_option hygiene false in
set_option quotPrecheck false in
local notation "G" => leviJacquetRegrouping.{uF, uV} F (a := b) (b := a) (c := c)
  (τ₂).representation (τ₁).representation (τ₃).representation
  (τ₂).isSmooth (τ₁).isSmooth (τ₃).isSmooth

set_option hygiene false in
set_option quotPrecheck false in
local notation "P₁" => zeroTwistPairProductEquiv.{uF, max uF uV} F
  (m := a + 1 + b) (n := c)
  («π₁» := twoBlockInduced F a b (τ₁).representation (τ₂).representation)
  («π₂» := (τ₃).representation)
  (firstPairStagesFactors.{uF, uV} F T (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "P₂" => zeroTwistPairProductEquiv.{uF, max uF uV} F
  (m := b) (n := a + 1 + c)
  («π₁» := (τ₂).representation)
  («π₂» := twoBlockInduced F a c (τ₁).representation (τ₃).representation)
  (lastPairStagesFactors.{uF, uV} F T (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => firstPairStagesFlatSource.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => lastPairStagesFlatSource.{uF, uV} F
  (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "L_out" => firstPairStagesFlatTarget.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "R_out" => lastPairStagesFlatTarget.{uF, uV} F
  (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃

set_option maxHeartbeats 1300000 in
/-- The raw input to the second adjacent swap obtained from a section of
\((BA)C\) by regrouping it as \(B(AC)\). -/
def firstPastPairRawMiddle (f : type_of% ((G).symm 0)) : induced T Q₂ δ₂ z₂ := by
  with_reducible_and_instances exact R (G f)

set_option hygiene false in
set_option quotPrecheck false in
local notation "I" => firstPastPairRawMiddle.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃

variable (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
  (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "M₁" => firstPairStagesOrderedSwap.{uF, uV} F
  (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ s₁ s₂ s₃ U
set_option hygiene false in
set_option quotPrecheck false in
local notation "M₂" => lastPairStagesOrderedSwap.{uF, uV} F
  (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃ V
set_option hygiene false in
set_option quotPrecheck false in
local notation "R_end" => lastPairStagesFlatten.{uF, uV} F
  (a := b) (b := c) (c := a) σ₂ σ₃ σ₁ s₂ s₃ s₁

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
/-- The first integral's raw output and the second integral's input agree
under the section identification. -/
theorem firstPastPairRawMiddle_heq
    (ν : AdditiveHaarMeasure F.Carrier) [SigmaFinite ν.measure]
    (hδ : ∀ i j, (ρ₁ i j).IsAdmissible)
    (hU : FirstPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ U)
    (A₁ : InducedMap T Q₁ δ₁ z₁ δ₁' z₁')
    (hA₁ : IsIntertwiningIntegral («T» := T) (B := Q₁) ν.measure w₁ δ₁ z₁ A₁)
    (f : type_of% (P₁ 0)) :
    (by
      with_reducible_and_instances exact HEq (I (M₁ f)) (A₁ (L f))
    : Prop) := by
  let x := M₁ f
  let y := G x
  let z := A₁ (L f)
  have hp := Representation.Equiv.apply_symm_apply P₁ f
  have h₁ := by
    with_reducible_and_instances
      exact firstPairStagesFlatIntegral.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U
        ν hδ hU A₁ hA₁ ((P₁).symm f)
  have hx := congrArg (fun q => M₁ q) hp
  have h₂ := by
    with_reducible_and_instances
      exact congrArg (firstPairStagesFlatten.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃) hx
  have hl := firstPairStagesFlatten_eq_leftNestedToFlat.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ x
  have hr := lastPairStagesFlatten_eq_rightNestedToFlat.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ y
  have hg := leviJacquetRegrouping_flat_heq.{uF, uV} F τ₂ τ₁ τ₃ x
  have hs := lastPairStagesFlatSource_heq.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ y
  have ht := firstPairStagesFlatTarget_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ z
  have he : HEq (L_out z) z := ht
  have h₃ : HEq (L_out z) (leftNestedToFlatCanonical.{uF, uV} F τ₂ τ₁ τ₃ x) := by
    dsimp only [z, x] at hl ⊢
    unfold firstPairStagesFlatSource
    with_reducible_and_instances exact heq_of_eq (h₁.trans (h₂.trans hl))
  have h₄ : HEq (R y) (L_out z) := by
    dsimp only [y] at hs hr ⊢
    with_reducible_and_instances exact hs.symm.trans ((heq_of_eq hr).trans (hg.trans h₃.symm))
  unfold firstPastPairRawMiddle
  dsimp only [x, y, z] at he h₄
  with_reducible_and_instances exact h₄.trans he

private abbrev firstPastPairSecondPermutationOnSource : Equiv.Perm (Fin (BlockShape.length Q₁)) :=
  v

local notation "v₀" => firstPastPairSecondPermutationOnSource (a := a) (b := b) (c := c)

/-- The composite permutation of the two adjacent exchanges. -/
abbrev firstPastPairFlatPermutation : Equiv.Perm (Fin (BlockShape.length Q₁)) :=
  v₀ * w₁

local notation "w" => firstPastPairFlatPermutation (a := a) (b := b) (c := c)

private theorem firstPastPairFlatPermutation_length_additive :
    (permutationInversions (BlockShape.length Q₁) w).card =
      (permutationInversions (BlockShape.length Q₁) w₁).card +
        (permutationInversions (BlockShape.length Q₁) v).card := by
  let w₀ : Equiv.Perm (Fin 3) := w₁
  have hw₀ : w₀ = Equiv.swap (0 : Fin 3) 1 :=
    blockDiagonalPermutation_firstPair a.succ b.succ c.succ
      (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
  change (permutationInversions 3 (Equiv.swap (1 : Fin 3) 2 * w₀)).card =
    (permutationInversions 3 w₀).card + (permutationInversions 3 (Equiv.swap (1 : Fin 3) 2)).card
  rw [hw₀]
  exact firstPastPair_length_additive

set_option maxHeartbeats 1200000 in
private theorem firstPastPair_secondFlatIntegral
    (ν : AdditiveHaarMeasure F.Carrier) [SigmaFinite ν.measure]
    (hδ₂ : ∀ i j, (ρ₂ i j).IsAdmissible)
    (hV : LastPairStagesIsIntegral.{uF, uV} F σ₂ σ₁ σ₃ ν s₂ s₁ s₃ V)
    (A₂ : InducedMap T Q₂ δ₂ z₂ (permutedBlocks w₂ δ₂) (permutedParameter w₂ z₂))
    (hA₂ : IsIntertwiningIntegral («T» := T) (B := Q₂) ν.measure w₂ δ₂ z₂ A₂)
    (y : type_of% (P₂ 0)) :
    (by
      with_reducible_and_instances exact HEq (R_end (M₂ y)) (A₂ (R y))
    : Prop) := by
  let f₂ := (P₂).symm y
  have hp := Representation.Equiv.apply_symm_apply P₂ y
  have hint := by
    with_reducible_and_instances
      exact lastPairStagesFlatIntegral.{uF, uV} F (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ s₂ s₁ s₃ V
        ν hδ₂ hV A₂ hA₂ f₂
  have hm := congrArg (fun q => M₂ q) hp
  have hf := by
    with_reducible_and_instances exact congrArg R_end hm
  have hx : R_out (A₂ (R y)) = R_end (M₂ y) := by
    dsimp only [f₂] at hint
    unfold lastPairStagesFlatSource
    with_reducible_and_instances exact hint.trans hf
  have ht := by
    with_reducible_and_instances
      exact lastPairStagesFlatTarget_heq.{uF, uV} F (a := b) (b := a) (c := c)
        σ₂ σ₁ σ₃ s₂ s₁ s₃ (A₂ (R y))
  exact (heq_of_eq hx.symm).trans ht

set_option maxHeartbeats 900000 in
private theorem firstPastPairRawCocycle
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (hδ : ∀ i, Representation.IsIrreducible (δ₁ i).representation ∧ (δ₁ i).IsAdmissible)
    (A₁ : InducedMap T Q₁ δ₁ z₁ δ₁' z₁')
    (A₂ : InducedMap T Q₂ δ₂ z₂ (permutedBlocks w₂ δ₂) (permutedParameter w₂ z₂))
    (A₃ : InducedMap T Q₁ δ₁ z₁ (permutedBlocks w δ₁) (permutedParameter w z₁))
    (hA₁ : IsIntertwiningIntegral («T» := T) (B := Q₁) ν.val.measure w₁ δ₁ z₁ A₁)
    (hA₂ : IsIntertwiningIntegral («T» := T) (B := Q₂) ν.val.measure w₂ δ₂ z₂ A₂)
    (hA₃ : IsIntertwiningIntegral («T» := T) (B := Q₁) ν.val.measure w δ₁ z₁ A₃)
    (f : induced T Q₁ δ₁ z₁) (x : induced T Q₂ δ₂ z₂)
    (hx : HEq x (A₁ f)) : HEq (A₂ x) (A₃ f) := by
  let μ : AdditiveHaarMeasure F.Carrier := ν.val
  have hex := by
    with_reducible_and_instances
      exact firstPastPair_lastIntegral_transport.{uF, uV} F (a := a) (b := b) (c := c)
        σ₁ σ₂ σ₃ s₁ s₂ s₃ μ.measure A₂ hA₂
  obtain ⟨A₂', hA₂', htransport⟩ := hex
  have hlen := firstPastPairFlatPermutation_length_additive (a := a) (b := b) (c := c)
  have h₁ := by
    with_reducible_and_instances exact htransport x (A₁ f) hx
  have h₂ := by
    with_reducible_and_instances
      exact integralCocycle_apply.{uF, uV} F ψ ν Q₁ δ₁ hδ w₁ v₀ hlen z₁
        A₁ A₂' A₃ f hA₁ hA₂' hA₃
  with_reducible_and_instances exact h₁.trans h₂

set_option maxHeartbeats 400000 in
set_option maxRecDepth 3000 in
/-- On the common convergence domain, the fine integral for the coarse
exchange has the section obtained from the two ordered adjacent maps. -/
theorem firstPastPairFlatIntegral
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ) [SigmaFinite ν.val.measure]
    (hδ₁ : ∀ i j, (ρ₁ i j).IsAdmissible) (hδ₂ : ∀ i j, (ρ₂ i j).IsAdmissible)
    (hδ : ∀ i, Representation.IsIrreducible (δ₁ i).representation ∧ (δ₁ i).IsAdmissible)
    (hU : FirstPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν.val s₁ s₂ s₃ U)
    (hV : LastPairStagesIsIntegral.{uF, uV} F σ₂ σ₁ σ₃ ν.val s₂ s₁ s₃ V)
    (A₁ : InducedMap T Q₁ δ₁ z₁ δ₁' z₁')
    (A₂ : InducedMap T Q₂ δ₂ z₂ (permutedBlocks w₂ δ₂) (permutedParameter w₂ z₂))
    (A₃ : InducedMap T Q₁ δ₁ z₁ (permutedBlocks w δ₁) (permutedParameter w z₁))
    (hA₁ : IsIntertwiningIntegral («T» := T) (B := Q₁) ν.val.measure w₁ δ₁ z₁ A₁)
    (hA₂ : IsIntertwiningIntegral («T» := T) (B := Q₂) ν.val.measure w₂ δ₂ z₂ A₂)
    (hA₃ : IsIntertwiningIntegral («T» := T) (B := Q₁) ν.val.measure w δ₁ z₁ A₃)
    (f : type_of% (P₁ 0)) :
    (by
      with_reducible_and_instances
        exact HEq (R_end (M₂ (G (M₁ f)))) (A₃ (L f))
    : Prop) := by
  let μ : AdditiveHaarMeasure F.Carrier := ν.val
  let x := M₁ f
  let y := G x
  have hmid := by
    with_reducible_and_instances
      exact firstPastPairRawMiddle_heq.{uF, uV} F (a := a) (b := b) (c := c)
        σ₁ σ₂ σ₃ s₁ s₂ s₃ U μ hδ₁ hU A₁ hA₁ f
  have hraw := by
    with_reducible_and_instances
      exact firstPastPairRawCocycle.{uF, uV} F (a := a) (b := b) (c := c)
        σ₁ σ₂ σ₃ s₁ s₂ s₃ ψ ν hδ A₁ A₂ A₃ hA₁ hA₂ hA₃ (L f) (I x) hmid
  have hout := by
    with_reducible_and_instances
      exact firstPastPair_secondFlatIntegral.{uF, uV} F (a := a) (b := b) (c := c)
        σ₁ σ₂ σ₃ s₁ s₂ s₃ V μ hδ₂ hV A₂ hA₂ y
  dsimp only [y] at hout
  unfold firstPastPairRawMiddle at hraw
  have hf := by
    with_reducible_and_instances exact hout.trans hraw
  dsimp only [x] at hf
  with_reducible_and_instances exact hf

end Langlands.Shahidi
