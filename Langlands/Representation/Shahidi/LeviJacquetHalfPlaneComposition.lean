import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetAdjacentComposition

/-! # The Jacquet scalar for the first-past-pair intertwining map -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

open private ComputesJacquet from Langlands.Representation.Shahidi.LeviJacquetSwapComposition

section Twist

variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ψ : UnitaryAdditiveCharacter F.Carrier)
  (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (s : ℂ)

/-- The determinant complex-power twist preserves the standard Whittaker
form and its underlying linear map. -/
def complexPowerTwistFunctionalEquiv :
    glFunctionals ψ n π ≃ₗ[ℂ] glFunctionals ψ n
      (twist ((T).determinantComplexPower (n + 1) s) π) :=
  twistFunctionalEquiv _ _ _ (determinantComplexPower_upperUnipotent F (n + 1) s) π

@[simp] theorem complexPowerTwistFunctionalEquiv_val (ℓ : glFunctionals ψ n π) :
    (complexPowerTwistFunctionalEquiv F ψ π s ℓ).val = ℓ.val := rfl

private theorem complexPowerTwist_isOfWhittakerType
    (hπ : IsOfWhittakerType n (standardCharacter ψ n) π) :
    IsOfWhittakerType n (standardCharacter ψ n)
      (twist ((T).determinantComplexPower (n + 1) s) π) :=
  (isOfWhittakerType_twist_iff (standardCharacter ψ n) _ π
    ((T).isOpen_ker_determinantComplexPower (n + 1) s)
    (determinantComplexPower_upperUnipotent F (n + 1) s)).mpr hπ

end Twist

section Stages

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))

local notation "π₁[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (a + 1) t) σ₁.representation
local notation "π₂[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (b + 1) t) σ₂.representation
local notation "π₃[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (c + 1) t) σ₃.representation
local notation "πBC[" t "," u "]" => twoBlockInduced F b c π₂[t] π₃[u]

local notation "S_L" => rightRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_L" => firstPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ_L" => firstPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃

local notation "S_R" => leftRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_R" => lastPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ_R" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 2400000 in
/-- Each inner map for the first adjacent swap computes its intertwining
integral with the specified scalar Haar measure. -/
abbrev FirstPairStagesIsIntegral (ν : AdditiveHaarMeasure F.Carrier) (s₁ s₂ s₃ : ℂ)
    (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃) : Prop :=
  ∀ i, IsIntertwiningIntegral.{uF, max uF uV} («T» := T) (B := S_L i) ν.measure
    (w_L i) (δ_L i) (firstPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃ i) (U i)

set_option maxHeartbeats 2400000 in
/-- Each inner map for the last adjacent swap computes its intertwining
integral with the specified scalar Haar measure. -/
abbrev LastPairStagesIsIntegral (ν : AdditiveHaarMeasure F.Carrier) (s₁ s₂ s₃ : ℂ)
    (V : LastPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃) : Prop :=
  ∀ i, IsIntertwiningIntegral.{uF, max uF uV} («T» := T) (B := S_R i) ν.measure
    (w_R i) (δ_R i) (lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃ i) (V i)

section FixedParameters

variable (s₁ s₂ s₃ : ℂ)
  (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
  (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (νJ : AdditiveHaarMeasure F.Carrier)
  (ℓ₁ : glFunctionals ψ a σ₁.representation) (ℓ₂ : glFunctionals ψ b σ₂.representation)
  (ℓ₃ : glFunctionals ψ c σ₃.representation)

set_option maxHeartbeats 2500000 in
private abbrev FirstPairPullback (d : ℂ) : Prop :=
  ∀ (J : TwoBlockInducedCarrier F a b π₁[s₁] π₂[s₂] →ₗ[ℂ] ℂ)
    (J' : TwoBlockInducedCarrier F b a π₂[s₂] π₁[s₁] →ₗ[ℂ] ℂ),
    ComputesJacquet.{uF, uV} F ψ νJ a b π₁[s₁] π₂[s₂] ℓ₁.val ℓ₂.val J →
    ComputesJacquet.{uF, uV} F ψ νJ b a π₂[s₂] π₁[s₁] ℓ₂.val ℓ₁.val J' →
    ∀ x : TwoBlockInducedCarrier F a b π₁[s₁] π₂[s₂],
      J' (firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U 0 x) = d * J x

set_option maxHeartbeats 2500000 in
private abbrev LastPairPullback (d : ℂ) : Prop :=
  ∀ (J : TwoBlockInducedCarrier F a c π₁[s₁] π₃[s₃] →ₗ[ℂ] ℂ)
    (J' : TwoBlockInducedCarrier F c a π₃[s₃] π₁[s₁] →ₗ[ℂ] ℂ),
    ComputesJacquet.{uF, uV} F ψ νJ a c π₁[s₁] π₃[s₃] ℓ₁.val ℓ₃.val J →
    ComputesJacquet.{uF, uV} F ψ νJ c a π₃[s₃] π₁[s₁] ℓ₃.val ℓ₁.val J' →
    ∀ x : TwoBlockInducedCarrier F a c π₁[s₁] π₃[s₃],
      J' (lastPairStagesInducingMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ V 1 x) = d * J x

set_option maxHeartbeats 1800000 in
/-- The pullback equation for any compatible stabilized Jacquet forms on
\(BC\), \(A(BC)\), and \((BC)A\). -/
abbrev FirstPastPairJacquetPullback
    (h₁ : IsSmooth π₁[s₁]) (h₂ : IsSmooth π₂[s₂]) (h₃ : IsSmooth π₃[s₃]) (d : ℂ) : Prop :=
    ∀ (JBC : glFunctionals ψ (b + 1 + c) πBC[s₂,s₃])
      (J₀ : glFunctionals ψ (a + 1 + (b + 1 + c))
        (twoBlockInduced F a (b + 1 + c) π₁[s₁] πBC[s₂,s₃]))
      (J₅ : glFunctionals ψ (b + 1 + c + 1 + a)
        (twoBlockInduced F (b + 1 + c) a πBC[s₂,s₃] π₁[s₁])),
      ComputesJacquet.{uF, uV} F ψ νJ b c π₂[s₂] π₃[s₃] ℓ₂.val ℓ₃.val JBC.val →
      ComputesJacquet.{uF, uV} F ψ νJ a (b + 1 + c) π₁[s₁] πBC[s₂,s₃]
        ℓ₁.val JBC.val J₀.val →
      ComputesJacquet.{uF, uV} F ψ νJ (b + 1 + c) a πBC[s₂,s₃] π₁[s₁]
        JBC.val ℓ₁.val J₅.val →
      ∀ f : TwoBlockInducedCarrier F a (b + 1 + c) π₁[s₁] πBC[s₂,s₃],
        J₅.val (firstPastPairStagesJacquetMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U V h₁ h₂ h₃ f) =
          d * J₀.val f

set_option maxHeartbeats 1800000 in
private theorem firstPairStagesOrderedMap_apply
    (x : TwoBlockInducedCarrier F a b π₁[s₁] π₂[s₂]) :
    firstPairStagesOrderedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U x =
      firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U 0 x := rfl

set_option maxHeartbeats 1800000 in
private theorem lastPairStagesOrderedMap_apply
    (x : TwoBlockInducedCarrier F a c π₁[s₁] π₃[s₃]) :
    lastPairStagesOrderedMap.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ V x =
      lastPairStagesInducingMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ V 1 x := rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
private theorem firstPastPairJacquetPullback_of_adjacent
    (ht₁ : IsOfWhittakerType a (standardCharacter ψ a) π₁[s₁])
    (ht₂ : IsOfWhittakerType b (standardCharacter ψ b) π₂[s₂])
    (ht₃ : IsOfWhittakerType c (standardCharacter ψ c) π₃[s₃])
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0) (hℓ₃ : ℓ₃.val ≠ 0)
    (dAB dAC : ℂ)
    (hU : FirstPairPullback.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U ψ νJ ℓ₁ ℓ₂ dAB)
    (hV : LastPairPullback.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ V ψ νJ ℓ₁ ℓ₃ dAC) :
    FirstPastPairJacquetPullback.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U V ψ νJ ℓ₁ ℓ₂ ℓ₃
      ht₁.1.1 ht₂.1.1 ht₃.1.1 (dAB * dAC) := by
  intro JBC J₀ J₅ hBC hJ₀ hJ₅ f
  let k₁ : glFunctionals ψ a π₁[s₁] :=
    ⟨ℓ₁.val, (complexPowerTwistFunctionalEquiv F ψ σ₁.representation s₁ ℓ₁).property⟩
  let k₂ : glFunctionals ψ b π₂[s₂] :=
    ⟨ℓ₂.val, (complexPowerTwistFunctionalEquiv F ψ σ₂.representation s₂ ℓ₂).property⟩
  let k₃ : glFunctionals ψ c π₃[s₃] :=
    ⟨ℓ₃.val, (complexPowerTwistFunctionalEquiv F ψ σ₃.representation s₃ ℓ₃).property⟩
  let U' := firstPairStagesOrderedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U
  let V' := lastPairStagesOrderedMap.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ V
  delta firstPastPairStagesJacquetMap
  with_reducible_and_instances
    refine leviJacquetSwapComposition_pullback_of_pairEquations.{uF, uV} F
      (a := a) (b := b) (c := c) (V₁ := σ₁) (V₂ := σ₂) (V₃ := σ₃)
      π₁[s₁] π₂[s₂] π₃[s₃] ψ νJ U' V' ht₁ ht₂ ht₃ k₁ k₂ k₃ hℓ₁ hℓ₂ hℓ₃
      JBC hBC J₀ J₅ hJ₀ hJ₅ dAB dAC ?_ ?_ f
  · intro J J' hJ hJ' x
    have hmap := firstPairStagesOrderedMap_apply.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U x
    exact (congrArg (fun y => J' y) hmap).trans (hU J J' hJ hJ' x)
  · intro J J' hJ hJ' x
    have hmap := lastPairStagesOrderedMap_apply.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ V x
    exact (congrArg (fun y => J' y) hmap).trans (hV J J' hJ hJ' x)

end FixedParameters

set_option maxHeartbeats 2400000 in
/-- On the intersection of the convergence half-planes for \(AB\) and \(AC\),
the first-past-pair map pulls back the target Jacquet form by the product of
the two signed pair scalars. -/
theorem firstPastPairStagesJacquetPullback_halfPlane
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν νJ : AdditiveHaarMeasure F.Carrier)
    (hψ : (T).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ a σ₁.representation) (h₂ : IsGeneric ψ b σ₂.representation)
    (h₃ : IsGeneric ψ c σ₃.representation)
    (ℓ₁ : glFunctionals ψ a σ₁.representation) (ℓ₂ : glFunctionals ψ b σ₂.representation)
    (ℓ₃ : glFunctionals ψ c σ₃.representation)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0) (hℓ₃ : ℓ₃.val ≠ 0)
    (ωAB ωAC : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (hωAB : ∀ i, Classification.HasScalarCharacter
      (Classification.twoBlockFactors (Nat.succ_pos a) (Nat.succ_pos b) σ₁ σ₂ i).representation
      GeneralLinear.scalar (ωAB i))
    (hωAC : ∀ i, Classification.HasScalarCharacter
      (Classification.twoBlockFactors (Nat.succ_pos a) (Nat.succ_pos c) σ₁ σ₃ i).representation
      GeneralLinear.scalar (ωAC i))
    (CAB CAC : RatFunc ℂ)
    (hCAB : (T).IsLeviShahidiLocalCoefficientFor σ₁.representation σ₂.representation ψ
      (rectangularMeasure ν (b + 1) (a + 1)) (rectangularMeasure νJ (b + 1) (a + 1))
      (rectangularMeasure νJ (a + 1) (b + 1)) ℓ₁.val ℓ₂.val CAB)
    (hCAC : (T).IsLeviShahidiLocalCoefficientFor σ₁.representation σ₃.representation ψ
      (rectangularMeasure ν (c + 1) (a + 1)) (rectangularMeasure νJ (c + 1) (a + 1))
      (rectangularMeasure νJ (a + 1) (c + 1)) ℓ₁.val ℓ₃.val CAC) :
    ∃ R : ℝ, ∀ (s₁ s₂ s₃ : ℂ), R < (s₁ - s₂).re → R < (s₁ - s₃).re →
      ∀ (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
        (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃),
        FirstPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ U →
        LastPairStagesIsIntegral.{uF, uV} F σ₂ σ₁ σ₃ ν s₂ s₁ s₃ V →
        FirstPastPairJacquetPullback.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U V ψ νJ ℓ₁ ℓ₂ ℓ₃
          (complexPowerTwist_isOfWhittakerType F ψ σ₁.representation s₁
            (isOfWhittakerType_of_isGeneric F h₁)).1.1
          (complexPowerTwist_isOfWhittakerType F ψ σ₂.representation s₂
            (isOfWhittakerType_of_isGeneric F h₂)).1.1
          (complexPowerTwist_isOfWhittakerType F ψ σ₃.representation s₃
            (isOfWhittakerType_of_isGeneric F h₃)).1.1
          (leviJacquetPairPullbackScalar F b (ωAB 0) CAB (s₁ - s₂) *
            leviJacquetPairPullbackScalar F c (ωAC 0) CAC (s₁ - s₃)) := by
  obtain ⟨RAB, hAB⟩ := firstPairStagesJacquetPullback_halfPlane.{uF, uV}
    (F := F) (a := a) (b := b) (c := c) σ₁ σ₂ σ₃ ψ ν νJ hψ h₁ h₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ ωAB hωAB CAB hCAB
  obtain ⟨RAC, hAC⟩ := lastPairStagesJacquetPullback_halfPlane.{uF, uV}
    (F := F) (a := b) (b := a) (c := c) σ₂ σ₁ σ₃ ψ ν νJ hψ h₁ h₃ ℓ₁ ℓ₃ hℓ₁ hℓ₃ ωAC hωAC CAC hCAC
  refine ⟨max RAB RAC, ?_⟩
  intro s₁ s₂ s₃ hsAB hsAC U V hU hV
  let ht₁ := complexPowerTwist_isOfWhittakerType F ψ σ₁.representation s₁
    (isOfWhittakerType_of_isGeneric F h₁)
  let ht₂ := complexPowerTwist_isOfWhittakerType F ψ σ₂.representation s₂
    (isOfWhittakerType_of_isGeneric F h₂)
  let ht₃ := complexPowerTwist_isOfWhittakerType F ψ σ₃.representation s₃
    (isOfWhittakerType_of_isGeneric F h₃)
  let dAB := leviJacquetPairPullbackScalar F b (ωAB 0) CAB (s₁ - s₂)
  let dAC := leviJacquetPairPullbackScalar F c (ωAC 0) CAC (s₁ - s₃)
  with_reducible_and_instances
    exact firstPastPairJacquetPullback_of_adjacent.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U V
      ψ νJ ℓ₁ ℓ₂ ℓ₃ ht₁ ht₂ ht₃ hℓ₁ hℓ₂ hℓ₃ dAB dAC
      (hAB s₁ s₂ s₃ (lt_of_le_of_lt (le_max_left RAB RAC) hsAB) U hU)
      (hAC s₂ s₁ s₃ (lt_of_le_of_lt (le_max_right RAB RAC) hsAC) V hV)

end Stages

end Langlands.Shahidi
