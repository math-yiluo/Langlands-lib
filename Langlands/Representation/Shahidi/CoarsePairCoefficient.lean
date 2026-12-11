import Langlands.Representation.Shahidi.CoarseJacquetPullback
import Langlands.Representation.Shahidi.MixedPairJacquet

/-! # The Jacquet scalar for the exchange with an induced pair -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private ComputesJacquet from Langlands.Representation.Shahidi.LeviJacquetSwapComposition

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "τ₁" => factorTwist F T (d := a + 1) σ₁ s₁
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃
local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) τ₂ τ₃
local notation "N_BC" => (b + 1 + c)
local notation "π₁" => SmoothRep.representation τ₁
local notation "πBC" => twoBlockInduced F b c
  (SmoothRep.representation τ₂) (SmoothRep.representation τ₃)
local notation "D" => twoBlockShape a N_BC
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "ρ" => Classification.twoBlockFactors (Nat.succ_pos a)
  (Nat.succ_pos N_BC) σ₁ BC
local notation "z" => (![s₁, 0] : Fin 2 → ℂ)
local notation "w" => Equiv.swap (0 : Fin 2) 1
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u_inner" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ u_inner
local notation "YSrc" => induced T D Y 0

set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₛ" => firstPastPairCoarsePairSource.{uF, uV} F (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "P" => firstPastPairCoarseSourceSectionEquiv.{uF, uV} F (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃

local notation "PairMap" => InducedMap T D ρ z (permutedBlocks (B := D) w ρ)
  (permutedParameter (B := D) w z)

set_option maxHeartbeats 850000 in
/-- The literal coarse source section read in the mixed pair model, with the
induced pair kept fixed. -/
def firstPastPairCoarseMixedSource (f : YSrc) : TwoBlockInducedCarrier F a N_BC π₁ πBC := by
  with_reducible_and_instances
    exact mixedPairSourceSection F (m := a) (n := N_BC) σ₁ BC s₁ (Eₛ f)

set_option maxHeartbeats 850000 in
/-- The exchanged literal coarse section read in the mixed pair model. -/
def firstPastPairCoarseMixedTarget (M : PairMap) (f : YSrc) :
    TwoBlockInducedCarrier F N_BC a πBC π₁ := by
  with_reducible_and_instances
    exact mixedPairTargetSection F (m := a) (n := N_BC) σ₁ BC s₁ (M (Eₛ f))

set_option hygiene false in
set_option quotPrecheck false in
local notation "F₀" => firstPastPairCoarseMixedSource.{uF, uV} F (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "F₅" => firstPastPairCoarseMixedTarget.{uF, uV} F (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃ M

set_option maxHeartbeats 1200000 in
private theorem mixedSource_eq_ordered (f : YSrc) :
    (by with_reducible_and_instances exact F₀ f = P f : Prop) := by
  unfold firstPastPairCoarseMixedSource
  with_reducible_and_instances
    have h₀ := mixedPairSourceSection_heq F (m := a) (n := N_BC) σ₁ BC s₁ (Eₛ f)
    have h₁ := firstPastPairCoarsePairSource_read.{uF, uV} F (a := a) (b := b) (c := c)
      σ₁ σ₂ σ₃ s₁ s₂ s₃ f
    exact eq_of_heq (h₀.symm.trans h₁)

variable
  (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
  (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃)

set_option hygiene false in
set_option quotPrecheck false in
local notation "C" => firstPastPairCoarseOrderedMap.{uF, uV} F (a := a) (b := b) (c := c)
  σ₁ σ₂ σ₃ s₁ s₂ s₃ U V
set_option hygiene false in
set_option quotPrecheck false in
local notation "L₅[" f "]" => twistedPairTargetSection σ₁ BC z (M (Eₛ f))

set_option maxHeartbeats 1200000 in
private theorem mixedTarget_eq_ordered (M : PairMap) (f : YSrc)
    (h : (by with_reducible_and_instances exact HEq L₅[f] (C f) : Prop)) :
    (by with_reducible_and_instances exact F₅ f = C f : Prop) := by
  unfold firstPastPairCoarseMixedTarget
  with_reducible_and_instances
    have h₅ := mixedPairTargetSection_heq F (m := a) (n := N_BC) σ₁ BC s₁ (M (Eₛ f))
    exact eq_of_heq (h₅.symm.trans h)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
/-- The signed coefficient and the ordered coarse pullback scalar are
inverse, by evaluation on a section where the source Jacquet form is nonzero. -/
theorem firstPastPairCoarse_scalar_mul_pullback (M : PairMap)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
    (ℓ₁ : (τ₁) →ₗ[ℂ] ℂ) (ℓBC : (BC) →ₗ[ℂ] ℂ)
    (J₀ : TwoBlockInducedCarrier F a N_BC π₁ πBC →ₗ[ℂ] ℂ)
    (J₅ : TwoBlockInducedCarrier F N_BC a πBC π₁ →ₗ[ℂ] ℂ) (hJ₀ne : J₀ ≠ 0)
    (hJ₀ : ComputesJacquet.{uF, uV} F ψ ν a N_BC π₁ πBC ℓ₁ ℓBC J₀)
    (hJ₅ : ComputesJacquet.{uF, uV} F ψ ν N_BC a πBC π₁ ℓBC ℓ₁ J₅)
    (k d : ℂ)
    (hPullback : FirstPastPairCoarseJacquetPullback.{uF, uV} F (a := a) (b := b) (c := c)
      σ₁ σ₂ σ₃ s₁ s₂ s₃ U V J₀ J₅ d)
    (hRead : ∀ f : YSrc, (by with_reducible_and_instances exact HEq L₅[f] (C f) : Prop))
    (hCoefficient : ∀ (f : YSrc) (v v' : ℂ),
      HasLeviJacquetIntegral a N_BC ψ (pairFunctional ℓ₁ ℓBC)
        (rectangularMeasure ν (N_BC + 1) (a + 1)) (twoBlockEval F a N_BC π₁ πBC (F₀ f)) v →
      HasLeviJacquetIntegral N_BC a ψ (pairFunctional ℓBC ℓ₁)
        (rectangularMeasure ν (a + 1) (N_BC + 1)) (twoBlockEval F N_BC a πBC π₁ (F₅ f)) v' →
      k * v' = v) :
    k * d = 1 := by
  have hex : ∃ x, J₀ x ≠ 0 := by
    by_contra! h
    exact hJ₀ne (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hex
  with_reducible_and_instances
    let f : YSrc := (P).symm x
    have hPf : P f = x := (P).apply_symm_apply x
    have hValue := congrArg (fun y => J₀ y) hPf
    have hf : J₀ (P f) ≠ 0 := (congrArg (fun v => v ≠ 0) hValue).mpr hx
    have h₀ := mixedSource_eq_ordered.{uF, uV} F (a := a) (b := b) (c := c)
      σ₁ σ₂ σ₃ s₁ s₂ s₃ f
    have h₅ := mixedTarget_eq_ordered.{uF, uV} F (a := a) (b := b) (c := c)
      σ₁ σ₂ σ₃ s₁ s₂ s₃ U V M f (hRead f)
    have he := hCoefficient f (J₀ (P f)) (J₅ (C f))
      (by simpa only [h₀] using hJ₀ (P f)) (by simpa only [h₅] using hJ₅ (C f))
    have heq : (k * d) * J₀ (P f) = 1 * J₀ (P f) :=
      (mul_assoc k d _).trans
        ((congrArg (fun v => k * v) (hPullback f).symm).trans (he.trans (one_mul _).symm))
    exact mul_right_cancel₀ hf heq

end Langlands.Shahidi
