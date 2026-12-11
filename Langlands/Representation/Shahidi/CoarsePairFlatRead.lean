import Langlands.Representation.NormalizedIntertwining.CoarseStagesZeroIntegral
import Langlands.Representation.Shahidi.CoarsePairTargetSection
import Langlands.Representation.Shahidi.LeviJacquetCoarseFlatComposition

/-! # Reading the coarse pair integral from the refined integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private permutedCoarseTargetStagesSection
  from Langlands.Representation.Shahidi.CoarsePairTargetSection

set_option maxHeartbeats 1200000 in
private theorem exists_coarseStagesIntegral_of_real
    {N : ℕ} (D : BlockShape N) (S : BlockRefinement D)
    (w : Equiv.Perm (Fin D.length))
    (δ : ∀ i, Blocks.{uF, uV} T (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    {u : ∀ i, Fin (S i).length → ℂ}
    (hu : (fun i j => (v i j : ℂ)) = u)
    (ν : AdditiveHaarMeasure F.Carrier)
    (A : InducedMap T (D.flatten S) (flattenedSmoothFamily F T D S δ)
      (flatParameter D S u)
      (permutedBlocks (B := D.flatten S) (refinedPermutation D S w)
        (flattenedSmoothFamily F T D S δ))
      (permutedParameter (B := D.flatten S) (refinedPermutation D S w)
        (flatParameter D S u)))
    (hY : ∀ i, (innerBlocks T D S δ u i).IsAdmissible)
    (hA : IsIntertwiningIntegral («T» := T) (B := D.flatten S)
      ν.measure (refinedPermutation D S w) (flattenedSmoothFamily F T D S δ)
      (flatParameter D S u) A)
    (readTarget : induced T (permutedShape D w)
        (permutedBlocks (B := D) w (innerBlocks T D S δ u))
        (permutedParameter (B := D) w 0) →
      induced T (permutedShape D w) (innerBlocks T (permutedShape D w)
        (permutedRefinement D S w) (fun i => δ (w⁻¹ i)) (fun i => u (w⁻¹ i))) 0)
    (hReadTarget : ∀ x, HEq (readTarget x) x) :
    ∃ L : InducedMap T D (innerBlocks T D S δ u) 0
        (permutedBlocks (B := D) w (innerBlocks T D S δ u))
        (permutedParameter (B := D) w 0),
      IsIntertwiningIntegral («T» := T) (B := D) ν.measure w (innerBlocks T D S δ u) 0 L ∧
      ∀ f, HEq (A (coarseStagesEquiv T D S δ u f))
        (coarseStagesEquiv T (permutedShape D w) (permutedRefinement D S w)
          (fun i => δ (w⁻¹ i)) (fun i => u (w⁻¹ i)) (readTarget (L f))) := by
  subst u
  let := ν.isAddHaar
  obtain ⟨L, hL, hEval⟩ :=
    exists_intertwiningIntegral_coarseStages_zero T D S w δ v ν.measure A hY hA
  refine ⟨L, hL, fun f => ?_⟩
  have hr := eq_of_heq (hReadTarget (L f))
  have he := congrArg (coarseStagesEquiv T (permutedShape D w) (permutedRefinement D S w)
    (fun i => δ (w⁻¹ i)) (fun i j => (v (w⁻¹ i) j : ℂ))) hr.symm
  exact (hEval f).trans (heq_of_eq he)

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => Equiv.swap (0 : Fin 2) 1
local notation "Q" => BlockShape.flatten D S
local notation "w_f" => firstPastPairCoarseRefinedPermutation (a := a) (b := b) (c := c)
local notation "z" => (![s₁, 0] : Fin 2 → ℂ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u_inner" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ u_inner
local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c)
  (factorTwist F T (d := b + 1) σ₂ s₂) (factorTwist F T (d := c + 1) σ₃ s₃)
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos a)
  (Nat.succ_pos (b + 1 + c)) σ₁ BC
local notation "YSrc" => induced T D Y 0
local notation "ρ" => flattenedSmoothFamily F T D S δ
local notation "u_f" => flatParameter D S u_inner
set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₛ" => firstPastPairCoarsePairSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => firstPastPairCoarseSourceSectionEquiv.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "J" => permutedCoarseTargetStagesSection.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "P'" => firstPastPairCoarseTargetSection.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => lastPairStagesFlatSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "L_end" => firstPairStagesFlatSource.{uF, uV} F σ₂ σ₃ σ₁ s₂ s₃ s₁

set_option maxHeartbeats 1500000 in
/-- Flatten the coarse source through its ordered pair realization. -/
def firstPastPairCoarseFlattenedSource (f : YSrc) : type_of% (R (P f)) :=
  R (P f)

set_option hygiene false in
set_option quotPrecheck false in
local notation "R_coarse" => firstPastPairCoarseFlattenedSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1800000 in
private theorem firstPastPairCoarseSourceSection_flat (f : YSrc) :
    (by
      with_reducible_and_instances exact R_coarse f = coarseStagesEquiv T D S δ u_inner f
    : Prop) := by
  with_reducible_and_instances
    unfold firstPastPairCoarseFlattenedSource lastPairStagesFlatSource
      firstPastPairCoarseSourceSectionEquiv
    rw [Representation.Equiv.symm_apply_apply]

set_option maxHeartbeats 1400000 in
private theorem firstPastPairOrderedTargetFlat_injective : Function.Injective L_end := by
  unfold firstPairStagesFlatSource
  exact (EquivLike.injective _).comp (EquivLike.injective _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
/-- A flat-section formula for the refined exchange determines the target of the
literal pair integral. The complex inner parameters are of real origin. -/
theorem firstPastPairCoarsePairTarget_read_of_flat
    (v : ∀ i, Fin (S i).length → ℝ)
    (hu : (fun i j => (v i j : ℂ)) = u_inner)
    (ν : AdditiveHaarMeasure F.Carrier)
    (hY : ∀ i, (Y i).IsAdmissible)
    (A : FirstPastPairRefinedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (hA : IsIntertwiningIntegral («T» := T) (B := Q) ν.measure w_f ρ u_f A)
    (M : InducedMap T D πAB z (permutedBlocks w πAB) (permutedParameter w z))
    (hM : IsIntertwiningIntegral («T» := T) (B := D) ν.measure w πAB z M)
    (f : YSrc) (g : type_of% (P' 0))
    (hFlat : HEq (A (R_coarse f)) (L_end g)) :
    (by
      with_reducible_and_instances
        exact HEq (twistedPairTargetSection σ₁ BC z (M (Eₛ f))) g
    : Prop) := by
  have hReadTarget (x : induced T (permutedShape D w) (permutedBlocks (B := D) w Y)
      (permutedParameter (B := D) w 0)) : HEq (J x) x := by
    delta permutedCoarseTargetStagesSection
    rfl
  have hex := by
    with_reducible_and_instances
      exact exists_coarseStagesIntegral_of_real F D S w δ v (u := u_inner) hu ν A hY hA
        J hReadTarget
  obtain ⟨L, hL, hFine⟩ := hex
  have hSource := firstPastPairCoarseSourceSection_flat.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have hA_source := by
    with_reducible_and_instances exact congrArg (fun x => A x) hSource
  have hTarget := by
    with_reducible_and_instances
      exact firstPastPairCoarseTargetStages.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ (J (L f))
  have hStages := by with_reducible_and_instances exact hFine f
  have hFineFlat := by
    with_reducible_and_instances
      exact hStages.symm.trans ((heq_of_eq hA_source.symm).trans hFlat)
  have hOrdered : L_end (P' (J (L f))) = L_end g := by
    with_reducible_and_instances
      exact eq_of_heq (hTarget.symm.trans hFineFlat)
  have hSection := firstPastPairOrderedTargetFlat_injective.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
    hOrdered
  have hRead := firstPastPairCoarsePairTarget_read.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ (L f)
  have hEval := firstPastPairCoarsePairIntegral.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ ν hL hM f
  have hReadEval := congrArg (twistedPairTargetSection σ₁ BC z) hEval
  have h := (heq_of_eq hReadEval.symm).trans (hRead.trans (heq_of_eq hSection))
  exact h

end Langlands.Shahidi
