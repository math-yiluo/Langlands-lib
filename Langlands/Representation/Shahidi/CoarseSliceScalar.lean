import Langlands.Representation.Shahidi.CoarseCoefficientProduct
import Langlands.Representation.Shahidi.CoarsePairCoefficient

/-! # The coefficient scalar on a fixed spectral slice -/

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
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private ComputesJacquet from Langlands.Representation.Shahidi.LeviJacquetSwapComposition
open private complexPowerTwist_isOfWhittakerType firstPairStagesOrderedMap_apply
  lastPairStagesOrderedMap_apply
  from Langlands.Representation.Shahidi.LeviJacquetHalfPlaneComposition

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "N_BC" => (b + 1 + c)
local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ s₂
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ s₃
local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) τ₂ τ₃
local notation "π₁[" t "]" => SmoothRep.representation (factorTwist F T (d := a + 1) σ₁ t)
local notation "π₂" => SmoothRep.representation τ₂
local notation "π₃" => SmoothRep.representation τ₃
local notation "πBC" => twoBlockInduced F b c π₂ π₃
local notation "D" => twoBlockShape a N_BC
local notation "S" => leftRefinement a.succ b.succ c.succ
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "ρ" => Classification.twoBlockFactors (Nat.succ_pos a)
  (Nat.succ_pos N_BC) σ₁ BC
local notation "z" => (![s₁, 0] : Fin 2 → ℂ)
local notation "w" => Equiv.swap (0 : Fin 2) 1
local notation "PairMap" => InducedMap T D ρ z (permutedBlocks (B := D) w ρ)
  (permutedParameter (B := D) w z)

set_option hygiene false in
set_option quotPrecheck false in
local notation "δ" => lastPairStagesBlocks.{uF, uV} F T σ₁ σ₂ σ₃
local notation "u_inner" => lastPairStagesParameters (a := a) (b := b) (c := c) s₁ s₂ s₃
local notation "Y" => innerBlocks T D S δ u_inner
set_option hygiene false in
set_option quotPrecheck false in
local notation "Eₛ" => firstPastPairCoarsePairSource.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃

set_option maxHeartbeats 1500000 in
/-- The two adjacent integrals and the literal coarse integral converge, and
the adjacent composite computes the literal coarse target in ordered sections. -/
abbrev FirstPastPairIntegralComparison (ν : AdditiveHaarMeasure F.Carrier) : Prop :=
  ∃ (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃) (M : PairMap),
    FirstPairStagesIsIntegral.{uF, uV} F σ₁ σ₂ σ₃ ν s₁ s₂ s₃ U ∧
    LastPairStagesIsIntegral.{uF, uV} F σ₂ σ₁ σ₃ ν s₂ s₁ s₃ V ∧
    IsIntertwiningIntegral («T» := T) (B := D) ν.measure w ρ z M ∧
    ∀ f : induced T D Y 0, (by
      with_reducible_and_instances
        exact HEq (twistedPairTargetSection σ₁ BC z (M (Eₛ f)))
          (firstPastPairCoarseOrderedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U V f)
    : Prop)

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 3000 in
/-- The adjacent and coarse Jacquet equations give the signed scalar equation
on the right half-line where their intertwining integrals agree. -/
theorem firstPastPairCoefficientScalarIdentity_of_integralComparison
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν νJ : AdditiveHaarMeasure F.Carrier)
    (hψ : (T).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ a σ₁.representation) (h₂ : IsGeneric ψ b σ₂.representation)
    (h₃ : IsGeneric ψ c σ₃.representation) (hBCG : IsGeneric ψ N_BC πBC)
    (ℓ₁ : glFunctionals ψ a σ₁.representation) (ℓ₂ : glFunctionals ψ b σ₂.representation)
    (ℓ₃ : glFunctionals ψ c σ₃.representation) (JBC : glFunctionals ψ N_BC πBC)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0) (hℓ₃ : ℓ₃.val ≠ 0) (hJBC : JBC.val ≠ 0)
    (hBC : ComputesJacquet.{uF, uV} F ψ νJ b c π₂ π₃ ℓ₂.val ℓ₃.val JBC.val)
    (ω₁ ω₂ ω₃ ωBC : F.Carrierˣ →* ℂˣ)
    (hωAB : ∀ i, Classification.HasScalarCharacter
      (Classification.twoBlockFactors (Nat.succ_pos a) (Nat.succ_pos b) σ₁ σ₂ i).representation
      GeneralLinear.scalar (![ω₁, ω₂] i))
    (hωAC : ∀ i, Classification.HasScalarCharacter
      (Classification.twoBlockFactors (Nat.succ_pos a) (Nat.succ_pos c) σ₁ σ₃ i).representation
      GeneralLinear.scalar (![ω₁, ω₃] i))
    (hωABC : ∀ i, Classification.HasScalarCharacter
      (ρ i).representation GeneralLinear.scalar (![ω₁, ωBC] i))
    (CAB CAC CABC : RatFunc ℂ)
    (hCAB : (T).IsLeviShahidiLocalCoefficientFor σ₁.representation σ₂.representation ψ
      (rectangularMeasure ν (b + 1) (a + 1)) (rectangularMeasure νJ (b + 1) (a + 1))
      (rectangularMeasure νJ (a + 1) (b + 1)) ℓ₁.val ℓ₂.val CAB)
    (hCAC : (T).IsLeviShahidiLocalCoefficientFor σ₁.representation σ₃.representation ψ
      (rectangularMeasure ν (c + 1) (a + 1)) (rectangularMeasure νJ (c + 1) (a + 1))
      (rectangularMeasure νJ (a + 1) (c + 1)) ℓ₁.val ℓ₃.val CAC)
    (hCABC : (T).IsLeviShahidiLocalCoefficientFor σ₁.representation πBC ψ
      (rectangularMeasure ν (N_BC + 1) (a + 1)) (rectangularMeasure νJ (N_BC + 1) (a + 1))
      (rectangularMeasure νJ (a + 1) (N_BC + 1)) ℓ₁.val JBC.val CABC)
    (hIntegral : ∃ R : ℝ, ∀ s : ℝ, R < s →
      FirstPastPairIntegralComparison.{uF, uV} F σ₁ σ₂ σ₃ (s : ℂ) s₂ s₃ ν) :
    FirstPastPairCoefficientScalarIdentity F b c ω₁ CAB CAC CABC s₂ s₃ := by
  obtain ⟨RAB, hAB⟩ := firstPairStagesJacquetPullback_halfPlane.{uF, uV}
    (F := F) σ₁ σ₂ σ₃ ψ ν νJ hψ h₁ h₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ ![ω₁, ω₂] hωAB CAB hCAB
  obtain ⟨RAC, hAC⟩ := lastPairStagesJacquetPullback_halfPlane.{uF, uV}
    (F := F) σ₂ σ₁ σ₃ ψ ν νJ hψ h₁ h₃ ℓ₁ ℓ₃ hℓ₁ hℓ₃ ![ω₁, ω₃] hωAC CAC hCAC
  let : (rectangularMeasure νJ (N_BC + 1) (a + 1)).IsAddHaarMeasure :=
    rectangularMeasure_isAddHaar νJ _ _
  let : (rectangularMeasure νJ (a + 1) (N_BC + 1)).IsAddHaarMeasure :=
    rectangularMeasure_isAddHaar νJ _ _
  obtain ⟨RABC, hABC⟩ := leviJacquetMixedPairCoefficient_halfPlane.{uF, max uF uV}
    F (m := a) (n := N_BC) σ₁ BC ψ ν hψ h₁ hBCG ℓ₁ JBC hℓ₁ hJBC
    (rectangularMeasure νJ (N_BC + 1) (a + 1)) (rectangularMeasure νJ (a + 1) (N_BC + 1))
    ![ω₁, ωBC] hωABC CABC hCABC
  obtain ⟨Rint, hInt⟩ := hIntegral
  refine ⟨max Rint (max (RAB + s₂.re) (max (RAC + s₃.re) RABC)), ?_⟩
  intro s hs
  have hs' := lt_of_le_of_lt (le_max_right _ _) hs
  have hs'' := lt_of_le_of_lt (le_max_right _ _) hs'
  have hsAB : RAB < ((s : ℂ) - s₂).re := by
    rw [Complex.sub_re, Complex.ofReal_re, lt_sub_iff_add_lt]
    exact lt_of_le_of_lt (le_max_left _ _) hs'
  have hsAC : RAC < ((s : ℂ) - s₃).re := by
    rw [Complex.sub_re, Complex.ofReal_re, lt_sub_iff_add_lt]
    exact lt_of_le_of_lt (le_max_left _ _) hs''
  have hsABC : RABC < (s : ℂ).re := by
    rw [Complex.ofReal_re]
    exact lt_of_le_of_lt (le_max_right _ _) hs''
  obtain ⟨U, V, M, hU, hV, hM, hRead⟩ := hInt s (lt_of_le_of_lt (le_max_left _ _) hs)
  let s₁ : ℂ := s
  let e₁ : glFunctionals ψ a π₁[s₁] :=
    ⟨ℓ₁.val, (complexPowerTwistFunctionalEquiv F ψ σ₁.representation s₁ ℓ₁).property⟩
  let e₂ : glFunctionals ψ b π₂ :=
    ⟨ℓ₂.val, (complexPowerTwistFunctionalEquiv F ψ σ₂.representation s₂ ℓ₂).property⟩
  let e₃ : glFunctionals ψ c π₃ :=
    ⟨ℓ₃.val, (complexPowerTwistFunctionalEquiv F ψ σ₃.representation s₃ ℓ₃).property⟩
  have ht₁ := complexPowerTwist_isOfWhittakerType F ψ σ₁.representation s₁
    (isOfWhittakerType_of_isGeneric F h₁)
  have ht₂ := complexPowerTwist_isOfWhittakerType F ψ σ₂.representation s₂
    (isOfWhittakerType_of_isGeneric F h₂)
  have ht₃ := complexPowerTwist_isOfWhittakerType F ψ σ₃.representation s₃
    (isOfWhittakerType_of_isGeneric F h₃)
  have htBC := isOfWhittakerType_of_isGeneric F hBCG
  let J₀ := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F π₁[s₁] πBC
    ψ νJ ht₁ htBC e₁ JBC hℓ₁ hJBC
  let J₅ := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F πBC π₁[s₁]
    ψ νJ htBC ht₁ JBC e₁ hJBC hℓ₁
  let dAB := leviJacquetPairPullbackScalar F b ω₁ CAB (s₁ - s₂)
  let dAC := leviJacquetPairPullbackScalar F c ω₁ CAC (s₁ - s₃)
  let k := (leviJacquetPairPullbackScalar F N_BC ω₁ CABC s₁)⁻¹
  with_reducible_and_instances
    have hPull : FirstPastPairCoarseJacquetPullback.{uF, uV} F
        σ₁ σ₂ σ₃ s₁ s₂ s₃ U V J₀.val.val J₅.val.val (dAB * dAC) := by
      refine firstPastPairCoarseOrderedMap_pullback_of_pairEquations.{uF, uV} F
        σ₁ σ₂ σ₃ s₁ s₂ s₃ U V ψ νJ ht₁ ht₂ ht₃ e₁ e₂ e₃ hℓ₁ hℓ₂ hℓ₃
        JBC hBC J₀.val J₅.val J₀.property.2 J₅.property.2 dAB dAC ?_ ?_
      · intro J J' hJ hJ' x
        have hmap := firstPairStagesOrderedMap_apply.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U x
        refine (congrArg (fun y => J' y) hmap).trans ?_
        simpa only [dAB, Matrix.cons_val_zero] using hAB s₁ s₂ s₃ hsAB U hU J J' hJ hJ' x
      · intro J J' hJ hJ' x
        have hmap := lastPairStagesOrderedMap_apply.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ V x
        refine (congrArg (fun y => J' y) hmap).trans ?_
        simpa only [dAC, Matrix.cons_val_zero] using hAC s₂ s₁ s₃ hsAC V hV J J' hJ hJ' x
    refine firstPastPairCoarse_scalar_mul_pullback.{uF, uV} F
      σ₁ σ₂ σ₃ s₁ s₂ s₃ U V M ψ νJ e₁.val JBC.val J₀.val.val J₅.val.val
      J₀.property.1 J₀.property.2 J₅.property.2 k (dAB * dAC) hPull hRead ?_
    intro f v v' hv hv'
    have he := hABC s₁ hsABC M hM (Eₛ f) v v'
      (by simpa only [firstPastPairCoarseMixedSource] using hv)
      (by simpa only [firstPastPairCoarseMixedTarget] using hv')
    simpa only [k, leviJacquetPairPullbackScalar, inv_inv, Matrix.cons_val_zero] using he

end Langlands.Shahidi
