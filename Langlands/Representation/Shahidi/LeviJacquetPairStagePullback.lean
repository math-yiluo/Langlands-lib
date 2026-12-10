import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetPairStageIntegral
import Langlands.Representation.Shahidi.LeviJacquetSwapComposition

/-! # Jacquet pullback under an adjacent stage map -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "τ" => (Equiv.swap (0 : Fin 2) 1)

open private ComputesJacquet from Langlands.Representation.Shahidi.LeviJacquetSwapComposition

/-- The pullback scalar for the signed two-block intertwining integral. -/
def leviJacquetPairPullbackScalar (F : PadicField.{uF} p) (n : ℕ)
    (ω : F.Carrierˣ →* ℂˣ) (C : RatFunc ℂ) (z : ℂ) : ℂ :=
  (((ω (-1) : ℂ) ^ (n + 1))⁻¹ *
    RatFunc.eval (RingHom.id ℂ) (spectralPoint F.canonicalTopologicalData.residueCardinality z) C)⁻¹

section Pair

variable {m n : ℕ}
  (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "D" => twoBlockShape m n
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B
local notation "πA[" s "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (m + 1) s) (SmoothRep.representation A)
local notation "πB[" s "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (n + 1) s) (SmoothRep.representation B)

private abbrev PairMap (s : Fin 2 → ℂ) :=
  InducedMap T D (B' := permutedShape D τ) πAB s
    (permutedBlocks (B := D) τ πAB) (permutedParameter (B := D) τ s)

private abbrev PairMapIsIntegral (ν : AdditiveHaarMeasure F.Carrier)
    (s : Fin 2 → ℂ) (M : PairMap A B s) : Prop :=
  IsIntertwiningIntegral.{uF, max uF uV} («T» := T) (B := D) ν.measure τ πAB s M

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- On a right half-plane, the signed two-block integral pulls back the
target stabilized Jacquet form by `leviJacquetPairPullbackScalar`. -/
theorem leviJacquetPairPullback_halfPlane
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν νJ : AdditiveHaarMeasure F.Carrier)
    (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation)
    (ℓA : glFunctionals ψ m A.representation) (ℓB : glFunctionals ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0)
    (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (hω : ∀ i, Classification.HasScalarCharacter (πAB i).representation GeneralLinear.scalar (ω i))
    (C : RatFunc ℂ)
    (hC : (T).IsLeviShahidiLocalCoefficientFor A.representation B.representation ψ
      (rectangularMeasure ν (n + 1) (m + 1)) (rectangularMeasure νJ (n + 1) (m + 1))
      (rectangularMeasure νJ (m + 1) (n + 1)) ℓA.val ℓB.val C) :
    ∃ R : ℝ, ∀ s : Fin 2 → ℂ, R < (s 0 - s 1).re →
      ∀ M : PairMap A B s, PairMapIsIntegral A B ν s M →
        ∀ (J : TwoBlockInducedCarrier F m n πA[s 0] πB[s 1] →ₗ[ℂ] ℂ)
          (J' : TwoBlockInducedCarrier F n m πB[s 1] πA[s 0] →ₗ[ℂ] ℂ),
          ComputesJacquet.{uF, uV} F ψ νJ m n πA[s 0] πB[s 1] ℓA.val ℓB.val J →
          ComputesJacquet.{uF, uV} F ψ νJ n m πB[s 1] πA[s 0] ℓB.val ℓA.val J' →
          ∀ f : induced T D πAB s,
            J' (twistedPairTargetSection A B s (M f)) =
              leviJacquetPairPullbackScalar F n (ω 0) C (s 0 - s 1) *
                J (twistedPairSourceEquiv A B s f) := by
  obtain ⟨R, hR⟩ := leviJacquetPairCoefficient_halfPlane A B ψ ν hψ hA hB ℓA ℓB hℓA hℓB
    (rectangularMeasure νJ (n + 1) (m + 1)) (rectangularMeasure νJ (m + 1) (n + 1)) ω hω C hC
  obtain ⟨R', hR'⟩ := hC
  refine ⟨max R R', fun s hs M hM J J' hJ hJ' f => ?_⟩
  let g := twistedPairSourceEquiv A B s f
  let g' := twistedPairTargetSection A B s (M f)
  have he := hR s ((le_max_left R R').trans_lt hs) M hM f (J g) (J' g') (hJ g) (hJ' g')
  have hpoint := hR' (s 0 - s 1) ((le_max_right R R').trans_lt hs)
  obtain ⟨v, hv, -⟩ := hpoint.2.1
  have hc := (hpoint.2.2 v hv).1
  exact (eq_inv_mul_iff_mul_eq₀ (mul_ne_zero
    (inv_ne_zero (pow_ne_zero _ (Units.ne_zero (ω 0 (-1))))) hc)).2 he

end Pair

open private SwapSlot SwapSlot.shape SwapSlot.family SwapSlot.parameter
  firstPairStagesSlot_eq lastPairStagesSlot_eq
  from Langlands.Representation.Shahidi.LeviJacquetPairStageIntegral

private theorem exists_slotSource_heq {T' : F.TopologicalData} {N : ℕ}
    {A B : SwapSlot.{uF, uV} T' N} (h : A = B)
    (f : induced T' (SwapSlot.shape A) (SwapSlot.family A) (SwapSlot.parameter A)) :
    ∃ g : induced T' (SwapSlot.shape B) (SwapSlot.family B) (SwapSlot.parameter B), HEq f g := by
  subst B
  exact ⟨f, HEq.rfl⟩

section Stages

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "AB" => twoBlockShape a b
local notation "BC" => twoBlockShape b c
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos a) (Nat.succ_pos b) σ₁ σ₂
local notation "πBC" => Classification.twoBlockFactors (Nat.succ_pos b) (Nat.succ_pos c) σ₂ σ₃
local notation "zAB" => (![s₁, s₂] : Fin 2 → ℂ)
local notation "zBC" => (![s₂, s₃] : Fin 2 → ℂ)
local notation "π₁[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (a + 1) t) (SmoothRep.representation σ₁)
local notation "π₂[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (b + 1) t) (SmoothRep.representation σ₂)
local notation "π₃[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (c + 1) t) (SmoothRep.representation σ₃)
local notation "VAB" => TwoBlockInducedCarrier F a b π₁[s₁] π₂[s₂]
local notation "VBC" => TwoBlockInducedCarrier F b c π₂[s₂] π₃[s₃]

set_option hygiene false in
set_option quotPrecheck false in
local notation "LMaps" => FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "RMaps" => LastPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "P_L" => firstPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃
set_option hygiene false in
set_option quotPrecheck false in
local notation "P_R" => lastPairStagesFactors.{uF, uV} F T σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem firstPairStagesInducingMaps_lift
    (M : LMaps) (x : VAB) :
    ∃ g : induced T AB πAB zAB,
      twistedPairSourceEquiv σ₁ σ₂ zAB g = x ∧
      twistedPairTargetSection σ₁ σ₂ zAB
        (firstPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M g) =
        firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ M 0 x := by
  let f := (P_L 0).symm x
  have hfx := (P_L 0).right_inv x
  obtain ⟨g, hfg⟩ := exists_slotSource_heq
    (firstPairStagesSlot_eq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃) f
  have hsrc := firstPairStagesFactors_pair_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ f g hfg
  have htgt := firstPairStagesInducingMaps_pair_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M f g hfg
  refine ⟨g, (eq_of_heq hsrc).symm.trans hfx, ?_⟩
  exact (eq_of_heq htgt).symm.trans (congrArg
    (fun y : VAB => firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ M 0 y) hfx)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem lastPairStagesInducingMaps_lift
    (M : RMaps) (x : VBC) :
    ∃ g : induced T BC πBC zBC,
      twistedPairSourceEquiv σ₂ σ₃ zBC g = x ∧
      twistedPairTargetSection σ₂ σ₃ zBC
        (lastPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M g) =
        lastPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ M 1 x := by
  let f := (P_R 1).symm x
  have hfx := (P_R 1).right_inv x
  obtain ⟨g, hfg⟩ := exists_slotSource_heq
    (lastPairStagesSlot_eq.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃) f
  have hsrc := lastPairStagesFactors_pair_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ f g hfg
  have htgt := lastPairStagesInducingMaps_pair_apply.{uF, uV} σ₁ σ₂ σ₃ s₁ s₂ s₃ M f g hfg
  refine ⟨g, (eq_of_heq hsrc).symm.trans hfx, ?_⟩
  exact (eq_of_heq htgt).symm.trans (congrArg
    (fun y : VBC => lastPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ M 1 y) hfx)

local notation "S_L" => rightRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_L" => firstPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ_L" => firstPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The first adjacent intertwining map pulls back the reversed pair Jacquet
form by the signed pair scalar on a right half-plane. -/
theorem firstPairStagesJacquetPullback_halfPlane
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν νJ : AdditiveHaarMeasure F.Carrier)
    (hψ : (T).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ a σ₁.representation) (h₂ : IsGeneric ψ b σ₂.representation)
    (ℓ₁ : glFunctionals ψ a σ₁.representation) (ℓ₂ : glFunctionals ψ b σ₂.representation)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0)
    (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (hω : ∀ i, Classification.HasScalarCharacter (πAB i).representation GeneralLinear.scalar (ω i))
    (C : RatFunc ℂ)
    (hC : (T).IsLeviShahidiLocalCoefficientFor σ₁.representation σ₂.representation ψ
      (rectangularMeasure ν (b + 1) (a + 1)) (rectangularMeasure νJ (b + 1) (a + 1))
      (rectangularMeasure νJ (a + 1) (b + 1)) ℓ₁.val ℓ₂.val C) :
    ∃ R : ℝ, ∀ (t₁ t₂ t₃ : ℂ), R < (t₁ - t₂).re →
      ∀ M : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ t₁ t₂ t₃,
        (∀ i, IsIntertwiningIntegral.{uF, max uF uV} («T» := T) (B := S_L i) ν.measure
          (w_L i) (δ_L i) (firstPairStagesParameters (a := a) (b := b) (c := c) t₁ t₂ t₃ i)
          (M i)) →
        ∀ (J : TwoBlockInducedCarrier F a b π₁[t₁] π₂[t₂] →ₗ[ℂ] ℂ)
          (J' : TwoBlockInducedCarrier F b a π₂[t₂] π₁[t₁] →ₗ[ℂ] ℂ),
          ComputesJacquet.{uF, uV} F ψ νJ a b π₁[t₁] π₂[t₂] ℓ₁.val ℓ₂.val J →
          ComputesJacquet.{uF, uV} F ψ νJ b a π₂[t₂] π₁[t₁] ℓ₂.val ℓ₁.val J' →
          ∀ x : TwoBlockInducedCarrier F a b π₁[t₁] π₂[t₂],
            J' (firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ t₁ t₂ t₃ M 0 x) =
              leviJacquetPairPullbackScalar F b (ω 0) C (t₁ - t₂) * J x := by
  obtain ⟨R, hR⟩ := leviJacquetPairPullback_halfPlane.{uF, uV} σ₁ σ₂ ψ ν νJ hψ h₁ h₂
    ℓ₁ ℓ₂ hℓ₁ hℓ₂ ω hω C hC
  refine ⟨R, ?_⟩
  intro t₁ t₂ t₃ hs M hM J J' hJ hJ' x
  let tAB : Fin 2 → ℂ := ![t₁, t₂]
  obtain ⟨g, hg, hg'⟩ := firstPairStagesInducingMaps_lift.{uF, uV} σ₁ σ₂ σ₃ t₁ t₂ t₃ M x
  let M' : PairMap.{uF, uV} σ₁ σ₂ tAB := firstPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ t₁ t₂ t₃ M
  have hM' : PairMapIsIntegral.{uF, uV} σ₁ σ₂ ν tAB M' :=
    firstPairStagesLiteralMap_isIntertwiningIntegral.{uF, uV} σ₁ σ₂ σ₃ t₁ t₂ t₃ ν.measure M hM
  have h := hR tAB hs M' hM' J J' hJ hJ' g
  change J' (twistedPairTargetSection σ₁ σ₂ tAB
    (firstPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ t₁ t₂ t₃ M g)) =
    leviJacquetPairPullbackScalar F b (ω 0) C (t₁ - t₂) *
      J (twistedPairSourceEquiv σ₁ σ₂ tAB g) at h
  exact (congrArg (fun y => J' y) hg').symm.trans
    (h.trans (congrArg (fun y => leviJacquetPairPullbackScalar F b (ω 0) C (t₁ - t₂) * J y) hg))

local notation "S_R" => leftRefinement (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "w_R" => lastPairSwapFamily (Nat.succ a) (Nat.succ b) (Nat.succ c)
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ_R" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃

set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The last adjacent intertwining map pulls back the reversed pair Jacquet
form by the signed pair scalar on a right half-plane. -/
theorem lastPairStagesJacquetPullback_halfPlane
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν νJ : AdditiveHaarMeasure F.Carrier)
    (hψ : (T).additiveConductor ψ = 0)
    (h₂ : IsGeneric ψ b σ₂.representation) (h₃ : IsGeneric ψ c σ₃.representation)
    (ℓ₂ : glFunctionals ψ b σ₂.representation) (ℓ₃ : glFunctionals ψ c σ₃.representation)
    (hℓ₂ : ℓ₂.val ≠ 0) (hℓ₃ : ℓ₃.val ≠ 0)
    (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (hω : ∀ i, Classification.HasScalarCharacter (πBC i).representation GeneralLinear.scalar (ω i))
    (C : RatFunc ℂ)
    (hC : (T).IsLeviShahidiLocalCoefficientFor σ₂.representation σ₃.representation ψ
      (rectangularMeasure ν (c + 1) (b + 1)) (rectangularMeasure νJ (c + 1) (b + 1))
      (rectangularMeasure νJ (b + 1) (c + 1)) ℓ₂.val ℓ₃.val C) :
    ∃ R : ℝ, ∀ (t₁ t₂ t₃ : ℂ), R < (t₂ - t₃).re →
      ∀ M : LastPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ t₁ t₂ t₃,
        (∀ i, IsIntertwiningIntegral.{uF, max uF uV} («T» := T) (B := S_R i) ν.measure
          (w_R i) (δ_R i) (lastPairStagesParameters (a := a) (b := b) (c := c) t₁ t₂ t₃ i)
          (M i)) →
        ∀ (J : TwoBlockInducedCarrier F b c π₂[t₂] π₃[t₃] →ₗ[ℂ] ℂ)
          (J' : TwoBlockInducedCarrier F c b π₃[t₃] π₂[t₂] →ₗ[ℂ] ℂ),
          ComputesJacquet.{uF, uV} F ψ νJ b c π₂[t₂] π₃[t₃] ℓ₂.val ℓ₃.val J →
          ComputesJacquet.{uF, uV} F ψ νJ c b π₃[t₃] π₂[t₂] ℓ₃.val ℓ₂.val J' →
          ∀ x : TwoBlockInducedCarrier F b c π₂[t₂] π₃[t₃],
            J' (lastPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ t₁ t₂ t₃ M 1 x) =
              leviJacquetPairPullbackScalar F c (ω 0) C (t₂ - t₃) * J x := by
  obtain ⟨R, hR⟩ := leviJacquetPairPullback_halfPlane.{uF, uV} σ₂ σ₃ ψ ν νJ hψ h₂ h₃
    ℓ₂ ℓ₃ hℓ₂ hℓ₃ ω hω C hC
  refine ⟨R, ?_⟩
  intro t₁ t₂ t₃ hs M hM J J' hJ hJ' x
  let tBC : Fin 2 → ℂ := ![t₂, t₃]
  obtain ⟨g, hg, hg'⟩ := lastPairStagesInducingMaps_lift.{uF, uV} σ₁ σ₂ σ₃ t₁ t₂ t₃ M x
  let M' : PairMap.{uF, uV} σ₂ σ₃ tBC := lastPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ t₁ t₂ t₃ M
  have hM' : PairMapIsIntegral.{uF, uV} σ₂ σ₃ ν tBC M' :=
    lastPairStagesLiteralMap_isIntertwiningIntegral.{uF, uV} σ₁ σ₂ σ₃ t₁ t₂ t₃ ν.measure M hM
  have h := hR tBC hs M' hM' J J' hJ hJ' g
  change J' (twistedPairTargetSection σ₂ σ₃ tBC
    (lastPairStagesLiteralMap.{uF, uV} σ₁ σ₂ σ₃ t₁ t₂ t₃ M g)) =
    leviJacquetPairPullbackScalar F c (ω 0) C (t₂ - t₃) *
      J (twistedPairSourceEquiv σ₂ σ₃ tBC g) at h
  exact (congrArg (fun y => J' y) hg').symm.trans
    (h.trans (congrArg (fun y => leviJacquetPairPullbackScalar F c (ω 0) C (t₂ - t₃) * J y) hg))

end Stages

end Langlands.Shahidi
