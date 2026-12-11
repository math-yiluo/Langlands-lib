import Langlands.Representation.Shahidi.CoarsePairSections
import Langlands.Representation.Shahidi.LeviJacquetCoarseTargetStages
import Langlands.Representation.Shahidi.LeviJacquetPairCoefficient
import Langlands.Representation.Shahidi.JacquetSwapFactorMaps

/-! # The ordered target section of the coarse pair exchange -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric NormalizedIntertwining Parabolic Whittaker
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private firstPairStagesInnerFamily_eq
  from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private lastPairStagesInnerFamily_eq
  from Langlands.Representation.Shahidi.LeviJacquetFlatLastSwap
open private leftSingletonShape rightSingletonShape leftSingletonEquiv rightSingletonEquiv
  leftFactorEquiv rightFactorEquiv from Langlands.Representation.Shahidi.JacquetThreeBlockRegrouping
open private orderedInnerEquiv_familyEq_apply_of_heq
  from Langlands.Representation.Shahidi.LeviJacquetPairStageTransport
open private productEquiv_trans_apply productEquiv_trans_symm_apply productEquiv_apply_heq_of_id
  from Langlands.Representation.Shahidi.CoarsePairSections
open private mixedTwistPairFactors
  from Langlands.Representation.Shahidi.CoarsePairIntegral
open private twistedPairBlockEquiv
  from Langlands.Representation.Shahidi.LeviJacquetPairFunctionalTransport
open private firstPastPairCoarseTargetShape_heq firstPastPairCoarseTargetRefinement_heq
  firstPastPairCoarseTargetBlocks_heq firstPastPairCoarseTargetParameters_heq
  swappedStageBlocks swappedStageParameters
  from Langlands.Representation.Shahidi.LeviJacquetCoarseTargetStages

set_option maxHeartbeats 1500000 in
private theorem productEquiv_apply_heq_of_rankCast
    {N N' : ℕ} {D : BlockShape N} {D' : BlockShape N'}
    (hN : N = N') (hD : HEq D D') (hL : (D).length = (D').length)
    {α : Blocks.{uF, uV} T D} {α' : Blocks.{uF, uV} T D'}
    {β : Blocks.{uF, uW} T D} {β' : Blocks.{uF, uW} T D'}
    (hα : HEq α α') (hβ : HEq β β')
    (e : ∀ i, (α i).representation.Equiv (β i).representation)
    (e' : ∀ i, (α' i).representation.Equiv (β' i).representation)
    (he : ∀ i, HEq (e i) (e' (Fin.cast hL i)))
    {f : type_of% (((T).normalizedProductInducedEquiv D e).symm 0)}
    {g : type_of% (((T).normalizedProductInducedEquiv D' e').symm 0)}
    (hfg : HEq f g) :
    HEq ((T).normalizedProductInducedEquiv D e f)
      ((T).normalizedProductInducedEquiv D' e' g) := by
  subst N'
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  have h : e = e' := funext fun i => eq_of_heq (he i)
  subst e'
  obtain rfl := eq_of_heq hfg
  rfl

set_option maxHeartbeats 1000000 in
private theorem coarseStagesSourceRankCast_apply_heq
    {N N' : ℕ} {D : BlockShape N} {D' : BlockShape N'}
    (hN : N = N') (hD : HEq D D')
    {S : BlockRefinement D} {S' : BlockRefinement D'}
    {δ : ∀ i, Blocks.{uF, uV} T (S i)} {δ' : ∀ i, Blocks.{uF, uV} T (S' i)}
    {u : ∀ i, Fin (S i).length → ℂ} {u' : ∀ i, Fin (S' i).length → ℂ}
    (hS : HEq S S') (hδ : HEq δ δ') (hu : HEq u u')
    (f : induced T D (innerBlocks T D S δ u) 0) :
    HEq (coarseStagesSourceRankCast T hN hD hS hδ hu f) f := by
  subst N'
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hu
  rfl

private theorem twistedInnerBlocks_heq_of_rankCast
    {N N' : ℕ} {D : BlockShape N} {D' : BlockShape N'}
    (hN : N = N') (hD : HEq D D')
    {S : BlockRefinement D} {S' : BlockRefinement D'}
    {δ : ∀ i, Blocks.{uF, uV} T (S i)} {δ' : ∀ i, Blocks.{uF, uV} T (S' i)}
    {u : ∀ i, Fin (S i).length → ℂ} {u' : ∀ i, Fin (S' i).length → ℂ}
    (hS : HEq S S') (hδ : HEq δ δ') (hu : HEq u u') :
    HEq (twistedBlocks T D (innerBlocks T D S δ u) 0)
      (twistedBlocks T D' (innerBlocks T D' S' δ' u') 0) := by
  subst N'
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hu
  rfl

section Pair

variable {m n : ℕ}
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier)) (s : ℂ)

local notation "C" => twoBlockShape n m
local notation "πBA" => Classification.twoBlockFactors (Nat.succ_pos n) (Nat.succ_pos m) B A
local notation "z" => (![s, 0] : Fin 2 → ℂ)
local notation "t" => exchangedParameter z
local notation "τ" => factorTwist F T A s

private def pairFirstZeroTwistEquiv :
    ∀ i : Fin 2, (pairFamily (factorTwist F T B 0).representation (τ).representation i).Equiv
      (pairFamily B.representation (τ).representation i) :=
  Fin.cases (zeroTwistEquiv T («D» := C) πBA 0)
    (Fin.cases (Representation.Equiv.refl _) finZeroElim)

private def mixedTwistExchangedFactors :
    ∀ i : Fin 2, (twistedBlocks T C πBA t i).representation.Equiv
      (pairFamily B.representation (τ).representation i) :=
  fun i => (twistedPairBlockEquiv B A t i).trans (pairFirstZeroTwistEquiv F A B s i)

set_option maxHeartbeats 1500000 in
private theorem mixedTwistExchangedFactors_apply (f : induced T C πBA t) :
    HEq ((T).normalizedProductInducedEquiv C (mixedTwistExchangedFactors F A B s) f)
      (twistedPairSourceEquiv B A t f) := by
  refine (heq_of_eq (productEquiv_trans_apply F C (twistedPairBlockEquiv B A t)
    (pairFirstZeroTwistEquiv F A B s) f)).trans ?_
  have hB : (factorTwist F T B 0).representation = B.representation :=
    twistedBlocks_zero_representation' T («D» := C) πBA 0
  have hlinear :
      ∀ i : Fin 2, (pairFirstZeroTwistEquiv F A B s i).toLinearMap = LinearMap.id := by
    intro i
    fin_cases i <;> rfl
  have hfamily :
      pairFamily (factorTwist F T B 0).representation (τ).representation =
        pairFamily B.representation (τ).representation := by
    rw [hB]
  exact productEquiv_apply_heq_of_id F C hfamily (pairFirstZeroTwistEquiv F A B s)
    hlinear (twistedPairSourceEquiv B A t f)

local notation "R" => mixedTwistExchangedFactors F A B s

private theorem mixedTwistFactors_pair_invFun_heq :
    HEq (mixedTwistPairFactors F A B s 1).toLinearEquiv.invFun
      (R 0).toLinearEquiv.invFun := by
  rfl

private theorem mixedTwistFactors_singleton_invFun_heq :
    HEq (mixedTwistPairFactors F A B s 0).toLinearEquiv.invFun
      (R 1).toLinearEquiv.invFun := by
  rfl

set_option maxHeartbeats 1500000 in
private theorem mixedTwistExchangedFactors_cancel_zero
    (Y : Blocks.{uF, uW} T C)
    (P : ∀ i : Fin 2, (Y i).representation.Equiv
      (pairFamily B.representation (τ).representation i))
    (f : induced T C Y 0) :
    HEq (twistedPairSourceEquiv B A t
      ((T).normalizedProductInducedEquiv C
        (fun i => ((zeroTwistEquiv T Y i).trans (P i)).trans (R i).symm) f))
      (zeroTwistPairProductEquiv F (m := n) (n := m)
        («π₁» := B.representation) («π₂» := (τ).representation) P f) := by
  let e (i : Fin 2) := (zeroTwistEquiv T Y i).trans (P i)
  let g : induced T C πBA t := (T).normalizedProductInducedEquiv C
    (fun i => (e i).trans (R i).symm) f
  have h := (mixedTwistExchangedFactors_apply F A B s g).symm
  have hc : (T).normalizedProductInducedEquiv C R g =
      (T).normalizedProductInducedEquiv C e f :=
    productEquiv_trans_symm_apply F C e R f
  rw [hc] at h
  exact h.trans (heq_of_eq (productEquiv_trans_apply F C (zeroTwistEquiv T Y) P f))

end Pair

section CoarseExchange

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "D" => twoBlockShape a (b + 1 + c)
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w" => Equiv.swap (0 : Fin 2) 1
local notation "D_w" => permutedShape D w
local notation "D'" => twoBlockShape (b + 1 + c) a
local notation "S'" => rightRefinement b.succ c.succ a.succ
  (Nat.succ_pos b) (Nat.succ_pos c) (Nat.succ_pos a)
local notation "hN" => Nat.add_comm a.succ (b.succ + c.succ)
local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃
local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) τ₂ τ₃
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos a)
  (Nat.succ_pos (b + 1 + c)) σ₁ BC
local notation "πBA" => Classification.twoBlockFactors (Nat.succ_pos (b + 1 + c))
  (Nat.succ_pos a) BC σ₁
local notation "z" => (![s₁, 0] : Fin 2 → ℂ)
local notation "t" => exchangedParameter z

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ'" => firstPairStagesBlocks.{uF, uV} F T σ₂ σ₃ σ₁
local notation "u" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "u'" => firstPairStagesParameters (a := b) (b := c) (c := a) s₂ s₃ s₁
local notation "Y" => innerBlocks T D S δ u
local notation "Y'" => innerBlocks T D' S' δ' u'

set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => lastPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "P'" => firstPairStagesFactors.{uF, uV} F T σ₂ σ₃ σ₁ s₂ s₃ s₁

set_option maxHeartbeats 2200000 in
private theorem firstPastPairCoarsePairFactor_toFun_heq :
    HEq (P 1).toLinearEquiv.toFun (P' 0).toLinearEquiv.toFun := by
  refine heq_of_eq (funext fun f => ?_)
  let C := twoBlockShape b c
  let r : Fin 2 → ℂ := ![s₂, s₃]
  let h := pairSmoothFamily_eq_twoBlockFactors (F := F) σ₂ σ₃
  let g := inducedFamilyEqEquiv («T» := T) C h r f
  have hfg := (inducedFamilyEqEquiv_apply_heq («T» := T) C h r f).symm
  have h₁ := lastPairStagesFactors_pair_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ f g hfg
  have h₂ := firstPairStagesFactors_pair_apply.{uF, uV} σ₂ σ₃ σ₁ s₂ s₃ s₁ f g hfg
  exact eq_of_heq (h₁.trans h₂.symm)

set_option maxHeartbeats 2800000 in
private theorem firstPastPairCoarseSingletonFactor_toFun_heq :
    HEq (P 0).toLinearEquiv.toFun (P' 1).toLinearEquiv.toFun := by
  refine heq_of_eq (funext fun f => ?_)
  let ha := Nat.succ_pos a
  let hb := Nat.succ_pos b
  let hc := Nat.succ_pos c
  let C := oneBlock (a + 1) ha
  let L := oneBlockInductionEquiv T ha (τ₁).representation (τ₁).isSmooth
  have h₁ := orderedInnerEquiv_familyEq_apply_of_heq
    («C» := threeBlocks a.succ b.succ c.succ ha hb hc) («D» := D)
    S (leftLabelEquiv a.succ b.succ c.succ ha hb hc)
    (leftLabelEquiv_size a.succ b.succ c.succ ha hb hc) (threeBlockSmoothFamily τ₁ τ₂ τ₃) 0
    (Q := C) (rightSingletonShape (a := a) (b := b) (c := c)) (fun _ => τ₁)
    (by funext j; fin_cases j; rfl)
    (lastPairStagesInnerFamily_eq.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃ 0)
    L (x := f) (y := f) HEq.rfl
  have h₂ := orderedInnerEquiv_familyEq_apply_of_heq
    («C» := threeBlocksRight b.succ c.succ a.succ hb hc ha) («D» := D')
    S' (rightLabelEquiv b.succ c.succ a.succ hb hc ha)
    (rightLabelEquiv_size b.succ c.succ a.succ hb hc ha) (threeBlockSmoothFamily τ₂ τ₃ τ₁) 1
    (Q := C) (leftSingletonShape (a := b) (b := c) (c := a)) (fun _ => τ₁)
    (by funext j; fin_cases j; rfl)
    (firstPairStagesInnerFamily_eq.{uF, uV} F T σ₂ σ₃ σ₁ s₂ s₃ s₁ 1)
    L (x := f) (y := f) HEq.rfl
  delta lastPairStagesFactors rightNestedFactorEquiv rightFactorEquiv rightSingletonEquiv
    firstPairStagesFactors leftNestedFactorEquiv leftFactorEquiv leftSingletonEquiv
  exact h₁.trans h₂.symm

set_option hygiene false in
set_option quotPrecheck false in
local notation "E" => firstPastPairCoarsePairFactors.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₜ" => firstPastPairCoarsePairTarget.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "G" => firstPastPairCoarseTargetRankCast.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
local notation "hD" => firstPastPairCoarseTargetShape_heq (a := a) (b := b) (c := c)
local notation "hS" => firstPastPairCoarseTargetRefinement_heq (a := a) (b := b) (c := c)
set_option hygiene false in
set_option quotPrecheck false in
local notation "hδ" => firstPastPairCoarseTargetBlocks_heq.{uF, uV} F σ₁ σ₂ σ₃
local notation "hu" => firstPastPairCoarseTargetParameters_heq (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "YTgt" => induced T D_w (permutedBlocks (B := D) w Y) (permutedParameter (B := D) w 0)
local notation "R" => mixedTwistPairFactors F (m := a) (n := b + 1 + c) σ₁ BC s₁
local notation "R'" => mixedTwistExchangedFactors F (m := a) (n := b + 1 + c) σ₁ BC s₁

set_option maxHeartbeats 1500000 in
/-- The slot equivalences of the coarse exchange after identifying its target
shape with the ordered pair followed by the singleton. -/
def firstPastPairOrderedCoarsePairTargetFactors :
    ∀ i : Fin 2, (twistedBlocks T D' Y' 0 i).representation.Equiv
      (twistedBlocks T D' πBA t i).representation :=
  fun i => ((zeroTwistEquiv T Y' i).trans (P' i)).trans (R' i).symm

set_option hygiene false in
set_option quotPrecheck false in
local notation "E'" => firstPastPairOrderedCoarsePairTargetFactors.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1500000 in
private def firstPastPairOrderedCoarsePairTargetEquiv :
    (induced T D' Y' 0).representation.Equiv (induced T D' πBA t).representation :=
  (T).normalizedProductInducedEquiv D' E'

set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₜ'" => firstPastPairOrderedCoarsePairTargetEquiv.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option hygiene false in
set_option quotPrecheck false in
local notation "pairProduct" => (T).normalizedProductInduced (twoBlockShape b c)
  (pairFamily (τ₂).representation (τ₃).representation)

private theorem smoothRepEquiv_heq_of_toFun_heq {d d' : ℕ}
    (hd : d = d')
    {A B : SmoothRep.{0, uF, uW} ℂ (GeneralLinear d F.Carrier)}
    {A' B' : SmoothRep.{0, uF, uW} ℂ (GeneralLinear d' F.Carrier)}
    (hA : HEq A A') (hB : HEq B B')
    (e : A.representation.Equiv B.representation)
    (e' : A'.representation.Equiv B'.representation)
    (he : HEq e.toLinearEquiv.toFun e'.toLinearEquiv.toFun) : HEq e e' := by
  subst d'
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  exact heq_of_eq (Representation.Equiv.ext (eq_of_heq he))

set_option maxHeartbeats 1500000 in
private theorem firstPastPairCoarsePairFactors_toFun (i : Fin 2) :
    (E i).toLinearEquiv.toFun = (R i).toLinearEquiv.invFun ∘
      ((P i).toLinearEquiv.toFun ∘ (zeroTwistEquiv T Y i).toLinearEquiv.toFun) := rfl

set_option maxHeartbeats 1500000 in
private theorem firstPastPairOrderedCoarsePairTargetFactors_toFun (i : Fin 2) :
    (E' i).toLinearEquiv.toFun = (R' i).toLinearEquiv.invFun ∘
      ((P' i).toLinearEquiv.toFun ∘ (zeroTwistEquiv T Y' i).toLinearEquiv.toFun) := rfl

set_option maxHeartbeats 3000000 in
private theorem firstPastPairCoarseTargetFactors_pair_heq : HEq (E 1) (E' 0) := by
  have hA : HEq (twistedBlocks T D Y 0 (1 : Fin 2))
      (twistedBlocks T D' Y' 0 (0 : Fin 2)) := by rfl
  have hD₀ : HEq (twistedBlocks T D πAB z (1 : Fin 2))
      (twistedBlocks T D' πBA t (0 : Fin 2)) := by rfl
  have he : (zeroTwistEquiv T Y (1 : Fin 2)).toLinearEquiv.toFun =
      (zeroTwistEquiv T Y' (0 : Fin 2)).toLinearEquiv.toFun := by rfl
  have hf := eq_of_heq (firstPastPairCoarsePairFactor_toFun_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
  have hg := eq_of_heq (mixedTwistFactors_pair_invFun_heq F (m := a) (n := b + 1 + c) σ₁ BC s₁)
  refine smoothRepEquiv_heq_of_toFun_heq F (d := (D).size (1 : Fin 2))
    (d' := (D').size (0 : Fin 2))
    rfl hA hD₀ (E 1) (E' 0) ?_
  have h₁ := heq_of_eq (firstPastPairCoarsePairFactors_toFun.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ 1)
  have h₂ := heq_of_eq
    (firstPastPairOrderedCoarsePairTargetFactors_toFun.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ 0)
  have h₃ := h₂.symm
  have h := heq_of_eq (congrArg₂ (· ∘ ·) hg (congrArg₂ (· ∘ ·) hf he))
  refine h₁.trans ?_
  refine HEq.trans ?_ h₃
  exact h

set_option maxHeartbeats 3000000 in
private theorem firstPastPairCoarseTargetFactors_singleton_heq : HEq (E 0) (E' 1) := by
  have hA : HEq (twistedBlocks T D Y 0 (0 : Fin 2))
      (twistedBlocks T D' Y' 0 (1 : Fin 2)) := by rfl
  have hD₀ : HEq (twistedBlocks T D πAB z (0 : Fin 2))
      (twistedBlocks T D' πBA t (1 : Fin 2)) := by rfl
  have he : (zeroTwistEquiv T Y (0 : Fin 2)).toLinearEquiv.toFun =
      (zeroTwistEquiv T Y' (1 : Fin 2)).toLinearEquiv.toFun := by rfl
  have hf := eq_of_heq (firstPastPairCoarseSingletonFactor_toFun_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
  have hg := eq_of_heq (mixedTwistFactors_singleton_invFun_heq F
    (m := a) (n := b + 1 + c) σ₁ BC s₁)
  refine smoothRepEquiv_heq_of_toFun_heq F (d := (D).size (0 : Fin 2))
    (d' := (D').size (1 : Fin 2))
    rfl hA hD₀ (E 0) (E' 1) ?_
  have h₁ := heq_of_eq (firstPastPairCoarsePairFactors_toFun.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ 0)
  have h₂ := heq_of_eq
    (firstPastPairOrderedCoarsePairTargetFactors_toFun.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ 1)
  have h₃ := h₂.symm
  have h := heq_of_eq (congrArg₂ (· ∘ ·) hg (congrArg₂ (· ∘ ·) hf he))
  refine h₁.trans ?_
  refine HEq.trans ?_ h₃
  exact h

set_option maxHeartbeats 1500000 in
private theorem firstPastPairCoarseTargetFactors_heq (i : Fin 2) :
    HEq (E (w⁻¹ i)) (E' i) := by
  have hp := firstPastPairCoarseTargetFactors_pair_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
  have hs := firstPastPairCoarseTargetFactors_singleton_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
  refine Fin.cases (motive := fun j => HEq (E (w⁻¹ j)) (E' j)) ?_ ?_ i
  · have e : w⁻¹ (0 : Fin 2) = 1 := rfl
    exact (congrArg (fun k : Fin 2 => HEq (E k) (E' 0)) e).mpr hp
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have e : w⁻¹ (0 : Fin 1).succ = 0 := rfl
    have e' : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    exact (congrArg₂ (fun k l : Fin 2 => HEq (E k) (E' l)) e e').mpr hs

set_option maxHeartbeats 1500000 in
private theorem firstPastPairCoarseTargetTwistedStages_heq :
    HEq (twistedBlocks T D_w (permutedBlocks (B := D) w Y) (permutedParameter (B := D) w 0))
      (twistedBlocks T D' Y' 0) := by
  have h := twistedInnerBlocks_heq_of_rankCast F hN hD hS hδ hu
  dsimp only [swappedStageBlocks, swappedStageParameters] at h
  dsimp only [permutedBlocks, permutedParameter]
  exact h

set_option maxHeartbeats 1000000 in
private theorem firstPastPairCoarseTargetTwistedPair_heq :
    HEq (twistedBlocks T D_w (permutedBlocks (B := D) w πAB) (permutedParameter (B := D) w z))
      (twistedBlocks T D' πBA t) := by
  apply blocks_heq_of_rankCast T hN hD rfl
  intro i
  fin_cases i <;> rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ_w" => swappedStageBlocks.{uF, uV} F σ₁ σ₂ σ₃
local notation "u_w" => swappedStageParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "S_w" => permutedRefinement D S w

set_option maxHeartbeats 1500000 in
private def permutedCoarseTargetStagesSection (f : YTgt) :
    induced T D_w (innerBlocks T D_w S_w δ_w u_w) 0 := by
  delta permutedBlocks permutedParameter at f
  delta swappedStageBlocks swappedStageParameters
  exact f

set_option hygiene false in
set_option quotPrecheck false in
local notation "J" => permutedCoarseTargetStagesSection.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1500000 in
private theorem firstPastPairCoarseTargetRankCast_heq (f : YTgt) :
    HEq (G (J f)) f := by
  dsimp only [firstPastPairCoarseTargetRankCast]
  have h := coarseStagesSourceRankCast_apply_heq F hN hD hS hδ hu (J f)
  exact h.trans (by rfl)

set_option maxHeartbeats 2200000 in
private theorem firstPastPairCoarseTargetRankTransport (f : YTgt) :
    (by
      with_reducible_and_instances
        exact HEq (Eₜ f) (Eₜ' (G (J f)))
    : Prop) := by
  dsimp only [firstPastPairCoarsePairTarget, firstPastPairOrderedCoarsePairTargetEquiv]
  have h := productEquiv_apply_heq_of_rankCast F («D» := D_w) («D'» := D') hN hD rfl
    (α := twistedBlocks T D_w (permutedBlocks (B := D) w Y) (permutedParameter (B := D) w 0))
    (α' := twistedBlocks T D' Y' 0)
    (β := twistedBlocks T D_w (permutedBlocks (B := D) w πAB) (permutedParameter (B := D) w z))
    (β' := twistedBlocks T D' πBA t)
    (firstPastPairCoarseTargetTwistedStages_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (firstPastPairCoarseTargetTwistedPair_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (fun i : Fin 2 => E (w⁻¹ i)) E'
    (firstPastPairCoarseTargetFactors_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (f := f) (g := G (J f))
    (firstPastPairCoarseTargetRankCast_heq.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f).symm
  exact h

set_option maxHeartbeats 2200000 in
/-- The literal permuted target, read as the ordered twisted product, is the
same section as that obtained by transporting the coarse stages. -/
theorem firstPastPairCoarsePairTarget_read (f : YTgt) :
    (by
      with_reducible_and_instances
        exact HEq (twistedPairTargetSection σ₁ BC z (Eₜ f))
          (firstPastPairCoarseTargetSection.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ (J f))
    : Prop) := by
  have h₁ := exchangedVector_heq σ₁ BC z (Eₜ f)
  have h₂ := firstPastPairCoarseTargetRankTransport.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ f
  have he := eq_of_heq (h₁.trans h₂)
  unfold twistedPairTargetSection
  rw [he]
  let hπ : (BC).representation = pairProduct := rfl
  let Q : ∀ i : Fin 2, (Y' i).representation.Equiv
      (pairFamily (BC).representation (τ₁).representation i) := by
    rw [hπ]
    exact P'
  have h := mixedTwistExchangedFactors_cancel_zero F (m := a) (n := b + 1 + c) σ₁ BC s₁ Y' Q (G (J f))
  dsimp only [firstPastPairOrderedCoarsePairTargetEquiv, firstPastPairOrderedCoarsePairTargetFactors,
    firstPastPairCoarseTargetSection]
  dsimp only [Q, hπ] at h
  exact h

end CoarseExchange

end Langlands.Shahidi
