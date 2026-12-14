import Langlands.Representation.Shahidi.LeviCoefficientSingleTest

/-! # The scalar equation for an exchange with a Whittaker type block -/

noncomputable section
set_option autoImplicit false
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

open private complexPowerTwist_isOfWhittakerType from Langlands.Representation.Shahidi.LeviJacquetHalfPlaneComposition
open private balancedJacquet_agreesWithCell from Langlands.Representation.Shahidi.LeviJacquetPairCoefficient
open private twoBlockEval_eq_of_actions_eq mixedPair_fixedFactor_eq
  from Langlands.Representation.Shahidi.MixedPairJacquet

section Pair
variable {m n : ℕ}
  (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => twoBlocks (m + 1) (n + 1) ha hb
local notation "πAB" => Classification.twoBlockFactors ha hb A B
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν νJ : AdditiveHaarMeasure F.Carrier)
  (hA : IsOfWhittakerType m (standardCharacter ψ m) A.representation)
  (hB : IsOfWhittakerType n (standardCharacter ψ n) B.representation)
  (hpres : HasExchangePresentation F (twoBlockShape m n) (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B) (Equiv.swap (0 : Fin 2) 1) ν)
  (ℓA : glFunctionals ψ m A.representation) (ℓB : glFunctionals ψ n B.representation)
  (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0)
  (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
  (hω : ∀ i, Classification.HasScalarCharacter (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B i).representation GeneralLinear.scalar (ω i))
  (C : RatFunc ℂ)
local notation "μ" => rectangularMeasure νJ (n+1) (m+1)
local notation "μ'" => rectangularMeasure νJ (m+1) (n+1)
variable (hC : F.canonicalTopologicalData.IsLeviShahidiLocalCoefficientFor A.representation B.representation ψ
      (rectangularMeasure ν (n + 1) (m + 1)) (rectangularMeasure νJ (n+1) (m+1))
      (rectangularMeasure νJ (m+1) (n+1)) ℓA.val ℓB.val C)
include hA hB hpres hℓA hℓB hω hC
omit hpres hℓA hℓB hω hC in
private theorem pairWhittaker (z : ℂ) :
    IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n ((T).shahidiTwistedPair z A.representation B.representation 0)
        ((T).shahidiTwistedPair z A.representation B.representation 1)) :=
  twoBlockInduced_isOfWhittakerType F ψ
    (complexPowerTwist_isOfWhittakerType F ψ A.representation (z / 2) hA)
    (complexPowerTwist_isOfWhittakerType F ψ B.representation (-(z / 2)) hB)

section Both
local notation "πA[" s "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (m + 1) s) (SmoothRep.representation A)
local notation "πB[" s "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (n + 1) s) (SmoothRep.representation B)
omit hpres in
set_option maxHeartbeats 650000 in
private theorem pairContinuation
    (J : ∀ s, glFunctionals ψ (m + 1 + n) ((T).shahidiSource ha hb s A.representation B.representation))
    (J' : ∀ s, glFunctionals ψ (n + 1 + m) ((T).shahidiSource hb ha s B.representation A.representation))
    (hJ : ∀ s, (T).IsLeviSourceJacquetFunctional s A.representation B.representation ψ ℓA.val ℓB.val μ (J s).val)
    (hJ' : ∀ s, (T).IsLeviSourceJacquetFunctional s B.representation A.representation ψ ℓB.val ℓA.val μ' (J' s).val)
    (P : TwoBlockIntertwinerPresentation ha hb A B)
    (hP : IsUnnormalizedPresentation («T» := T) (B := D) ν.measure τ πAB P) :
    ∃ R : ℝ, ∀ t : Fin 2 → ℂ, R < (t 0 - t 1).re → P.IsRegularAt t ∧
      ∀ f : induced T D πAB t,
        ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ *
            C.num.eval (spectralPoint (T).residueCardinality (t 0 - t 1)) *
            leviTargetFunctional A B ψ J' t (P.value t f) =
          C.denom.eval (spectralPoint (T).residueCardinality (t 0 - t 1)) *
            leviSourceFunctional A B ψ J t f := by
  let := ν.isAddHaar
  let : (μ).IsAddHaarMeasure := rectangularMeasure_isAddHaar νJ _ _
  let : (μ').IsAddHaarMeasure := rectangularMeasure_isAddHaar νJ _ _
  have hν : SigmaFinite ν.measure := inferInstance
  exact leviCoefficientEquation_halfPlane A B ν hν hω ψ
    (pairWhittaker F A B ψ hA hB)
    (fun z => pairWhittaker F B A ψ hB hA (-z))
    ℓA ℓB hℓA hℓB μ μ' J
    (fun z => balancedJacquet_agreesWithCell A B ψ ℓA.val ℓB.val μ z (J z) (hJ z))
    J' (fun z => balancedJacquet_agreesWithCell B A ψ ℓB.val ℓA.val μ' z (J' z) (hJ' z))
    P hP C hC

omit hpres in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 650000 in
private theorem pairEquationFor
    (J : ∀ s, glFunctionals ψ (m + 1 + n) ((T).shahidiSource ha hb s A.representation B.representation))
    (J' : ∀ s, glFunctionals ψ (n + 1 + m) ((T).shahidiSource hb ha s B.representation A.representation))
    (hJ : ∀ s, (T).IsLeviSourceJacquetFunctional s A.representation B.representation ψ ℓA.val ℓB.val μ (J s).val)
    (hJ' : ∀ s, (T).IsLeviSourceJacquetFunctional s B.representation A.representation ψ ℓB.val ℓA.val μ' (J' s).val)
    (P : TwoBlockIntertwinerPresentation ha hb A B)
    (hP : IsUnnormalizedPresentation («T» := T) (B := D) ν.measure τ πAB P) :
    ∃ R : ℝ, ∀ s : Fin 2 → ℂ, R < (s 0 - s 1).re →
      ∀ M : InducedMap T D πAB s (permutedBlocks τ πAB) (permutedParameter (B := D) τ s),
        IsIntertwiningIntegral («T» := T) (B := D) ν.measure τ πAB s M →
        ∀ (f : induced T D πAB s) (v v' : ℂ),
          HasLeviJacquetIntegral m n ψ (pairFunctional ℓA.val ℓB.val) μ
            (twoBlockEval F m n πA[s 0] πB[s 1] (twistedPairSourceEquiv A B s f)) v →
          HasLeviJacquetIntegral n m ψ (pairFunctional ℓB.val ℓA.val) μ'
            (twoBlockEval F n m πB[s 1] πA[s 0] (twistedPairTargetSection A B s (M f))) v' →
          ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ *
            RatFunc.eval (RingHom.id ℂ) (spectralPoint (T).residueCardinality (s 0 - s 1)) C *
            v' = v := by
  have hcont := pairContinuation.{uF,uV} F (m := m) (n := n) A B ψ ν νJ hA hB ℓA ℓB hℓA hℓB ω hω C hC J J' hJ hJ' P hP
  let R := hcont.choose
  have hR := hcont.choose_spec
  obtain ⟨a, haC⟩ := hC
  obtain ⟨c, hc⟩ := hP
  refine ⟨max R (max a c), fun s hs M hM f v v' hv hv' => ?_⟩
  have hmax := lt_of_le_of_lt (le_max_right R (max a c)) hs
  have hden := (haC (s 0 - s 1) (lt_of_le_of_lt (le_max_left a c) hmax)).1
  have hinv : ∀ ij ∈ permutationInversions (D).length τ, c < (s ij.1 - s ij.2).re := by
    rw [permutationInversions_swap_adjacent (i := (0 : Fin 2)) (j := 1) rfl]
    intro ij hij
    rw [Finset.mem_singleton] at hij
    subst ij
    exact lt_of_le_of_lt (le_max_right a c) hmax
  have hMeq := IsIntertwiningIntegral.unique hM (hc s hinv).2
  rw [hMeq] at hv'
  have eqSource := HasActionStableIntegral.unique
    (leviJacquet_commonAdmissibleTruncations F (n + 1) (m + 1)) hv
    (hasLeviJacquetIntegral_leviSourceFunctional A B ψ ℓA.val ℓB.val μ J hJ s f)
  have eqTarget := HasActionStableIntegral.unique
    (leviJacquet_commonAdmissibleTruncations F (m + 1) (n + 1)) hv'
    (hasLeviJacquetIntegral_leviTargetFunctional A B ψ ℓA.val ℓB.val μ' J' hJ' s (P.value s f))
  have h := (hR s (lt_of_le_of_lt (le_max_left R (max a c)) hs)).2 f
  rw [← eqSource, ← eqTarget] at h
  change _ * (C.num.eval _ / C.denom.eval _) * v' = v
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hden, mul_comm v]
  exact h

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 650000 in
private theorem pairEquation :
    ∃ R : ℝ, ∀ s : Fin 2 → ℂ, R < (s 0 - s 1).re →
      ∀ M : InducedMap T D πAB s (permutedBlocks τ πAB) (permutedParameter (B := D) τ s),
        IsIntertwiningIntegral («T» := T) (B := D) ν.measure τ πAB s M →
        ∀ (f : induced T D πAB s) (v v' : ℂ),
          HasLeviJacquetIntegral m n ψ (pairFunctional ℓA.val ℓB.val) μ
            (twoBlockEval F m n πA[s 0] πB[s 1] (twistedPairSourceEquiv A B s f)) v →
          HasLeviJacquetIntegral n m ψ (pairFunctional ℓB.val ℓA.val) μ'
            (twoBlockEval F n m πB[s 1] πA[s 0] (twistedPairTargetSection A B s (M f))) v' →
          ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ *
            RatFunc.eval (RingHom.id ℂ) (spectralPoint (T).residueCardinality (s 0 - s 1)) C *
            v' = v := by
  obtain ⟨P, hP⟩ := hpres
  let hex := balancedSourceJacquet_of_whittakerType.{uF,uV} F A B ψ hA hB ℓA ℓB hℓA hℓB νJ
  let hex' := balancedSourceJacquet_of_whittakerType.{uF,uV} F B A ψ hB hA ℓB ℓA hℓB hℓA νJ
  let J := fun s => (hex s).choose
  let J' := fun s => (hex' s).choose
  have hJ (s : ℂ) : (T).IsLeviSourceJacquetFunctional s A.representation B.representation ψ ℓA.val ℓB.val μ (J s).val := (hex s).choose_spec.2
  have hJ' (s : ℂ) : (T).IsLeviSourceJacquetFunctional s B.representation A.representation ψ ℓB.val ℓA.val μ' (J' s).val := (hex' s).choose_spec.2
  exact pairEquationFor.{uF,uV} F (m := m) (n := n) A B ψ ν νJ hA hB ℓA ℓB hℓA hℓB ω hω C hC J J' hJ hJ' P hP

end Both
local notation "w" => Equiv.swap (0 : Fin 2) 1
local notation "z[" t "]" => (![t, 0] : Fin 2 → ℂ)
local notation "πA[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (m + 1) t)
    (SmoothRep.representation A)
local notation "πB" => SmoothRep.representation B
local notation "πB₀" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (n + 1) 0)
    (SmoothRep.representation B)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
/-- Signed Jacquet equation for a varying first block and a fixed second block
on a right half-plane, with the original second action. -/
abbrev HasMixedPairJacquetEquation : Prop :=
    (by
      with_reducible_and_instances
        exact ∃ R : ℝ, ∀ s : ℂ, R < s.re →
          ∀ M : InducedMap T D πAB z[s] (permutedBlocks (B := D) w πAB)
            (permutedParameter (B := D) w z[s]),
            IsIntertwiningIntegral («T» := T) (B := D) ν.measure w πAB z[s] M →
            ∀ (f : induced T D πAB z[s]) (v v' : ℂ),
              HasLeviJacquetIntegral m n ψ (pairFunctional ℓA.val ℓB.val) μ
                (twoBlockEval F m n πA[s] πB (mixedPairSourceSection F A B s f)) v →
              HasLeviJacquetIntegral n m ψ (pairFunctional ℓB.val ℓA.val) μ'
                (twoBlockEval F n m πB πA[s] (mixedPairTargetSection F A B s (M f))) v' →
              ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ *
                RatFunc.eval (RingHom.id ℂ) (spectralPoint (T).residueCardinality s) C *
                v' = v
    : Prop)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
theorem mixedPairEquation_of_whittakerType :
    HasMixedPairJacquetEquation.{uF,uV} F A B ψ ν νJ ℓA ℓB ω C := by
  obtain ⟨R, hR⟩ := pairEquation.{uF,uV} F (m := m) (n := n) A B ψ ν νJ hA hB hpres ℓA ℓB hℓA hℓB ω hω C hC
  refine ⟨R, fun s hs M hM f v v' hv hv' => ?_⟩
  have hz : z[s] 0 - z[s] 1 = s := by simp
  have hs' : R < (z[s] 0 - z[s] 1).re := by rw [hz]; exact hs
  have h := by with_reducible_and_instances exact hR z[s] hs' M hM f v v'
  have hzero := mixedPair_fixedFactor_eq F B
  have hsource := twoBlockEval_eq_of_actions_eq F (m := m) (n := n)
    (π₁ := πA[s]) (π₂ := πB₀) (σ₁ := πA[s]) (σ₂ := πB)
    rfl hzero (mixedPairSourceSection_heq F A B s f)
  have htarget := twoBlockEval_eq_of_actions_eq F (m := n) (n := m)
    (π₁ := πB₀) (π₂ := πA[s]) (σ₁ := πB) (σ₂ := πA[s])
    hzero rfl (mixedPairTargetSection_heq F A B s (M f))
  have hv₀ := (congrArg (fun e => HasLeviJacquetIntegral m n ψ
    (pairFunctional ℓA.val ℓB.val) μ e v) hsource).mpr hv
  have hv₁ := (congrArg (fun e => HasLeviJacquetIntegral n m ψ
    (pairFunctional ℓB.val ℓA.val) μ' e v') htarget).mpr hv'
  simpa only [hz] using h hv₀ hv₁


end Pair
open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private ComputesJacquet from Langlands.Representation.Shahidi.LeviJacquetSwapComposition
open private firstPairStagesOrderedMap_apply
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
set_option maxHeartbeats 6400000 in
set_option maxRecDepth 3000 in
/-- The adjacent and coarse Jacquet equations give the signed scalar equation
on the right half-line where their intertwining integrals agree. -/
theorem firstPastPairCoefficientScalarIdentity_of_whittakerType
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν νJ : AdditiveHaarMeasure F.Carrier)
    (hψ : (T).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ a σ₁.representation) (h₂ : IsGeneric ψ b σ₂.representation)
    (h₃ : IsGeneric ψ c σ₃.representation)
    (hBCG : IsOfWhittakerType N_BC (standardCharacter ψ N_BC) πBC)
    (hpres : HasExchangePresentation F D ρ w ν)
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
  obtain ⟨RABC, hABC⟩ := mixedPairEquation_of_whittakerType.{uF,uV} F (m := a) (n := N_BC) σ₁ BC ψ ν νJ
    (isOfWhittakerType_of_isGeneric F h₁) hBCG hpres ℓ₁ JBC hℓ₁ hJBC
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
  have htBC := hBCG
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

