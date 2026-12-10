import Langlands.Representation.Shahidi.LeviJacquetAnalytic
import Langlands.Representation.Shahidi.LeviJacquetInductionStages
import Langlands.Representation.Shahidi.LeviJacquetPairFunctionalTransport
import Langlands.Representation.NormalizedIntertwining.UnnormalizedPositiveRank

/-! # The pair coefficient equation on ordered twisted products -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining RankinSelberg Whittaker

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

variable {m n : ℕ}
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => twoBlocks (m + 1) (n + 1) ha hb
local notation "πAB" => Classification.twoBlockFactors ha hb A B
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)
local notation "πA[" s "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (m + 1) s) (SmoothRep.representation A)
local notation "πB[" s "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (n + 1) s) (SmoothRep.representation B)
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier
local notation "Mat'" => Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier

set_option maxHeartbeats 850000 in
/-- Read the permuted target section in the literal product of the reversed
twisted factors. -/
def twistedPairTargetSection (s : Fin 2 → ℂ)
    (g : induced T (permutedShape D τ) (permutedBlocks τ πAB) (permutedParameter (B := D) τ s)) :
    TwoBlockInducedCarrier F n m πB[s 1] πA[s 0] :=
  twistedPairSourceEquiv B A (exchangedParameter s) (exchangedVector A B s g)

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

set_option maxHeartbeats 1800000 in
private theorem balancedJacquet_agreesWithCell (ℓA : A →ₗ[ℂ] ℂ) (ℓB : B →ₗ[ℂ] ℂ)
    (μ : Measure Mat) (z : ℂ)
    (J : glFunctionals ψ (m + 1 + n)
      ((T).shahidiSource ha hb z A.representation B.representation))
    (hJ : (T).IsLeviSourceJacquetFunctional z A.representation B.representation ψ
      ℓA ℓB μ J.val)
    (f : twoBlockCellSubmodule F m n ((T).shahidiTwistedPair z A.representation B.representation 0)
      ((T).shahidiTwistedPair z A.representation B.representation 1)) :
    J.val f.val = ∫ x, jacquetIntegrand m n ψ (pairFunctional ℓA ℓB)
      (twoBlockEval F m n _ _ f.val) x ∂μ := by
  let j := jacquetIntegrand m n ψ (pairFunctional ℓA ℓB)
    (twoBlockEval F m n _ _ f.val)
  have h := hJ f.val
  change HasActionStableIntegral (upperUnipotent (n + 1) F.Carrier ×
    upperUnipotent (m + 1) F.Carrier) μ j (J.val f.val) at h
  change J.val f.val = ∫ x, j x ∂μ
  have hj : HasCompactSupport j :=
    (f.property.2.comp_left (map_zero (pairFunctional ℓA ℓB))).mul_left
  obtain ⟨Γ, hΓ, K, hK, hstab⟩ := h
  obtain ⟨L, hL, hcontains, hstable⟩ :=
    exists_compactOpen_radical_contains F Γ hΓ ((K : Set Mat) ∪ tsupport j) (hK.union hj.isCompact)
  rw [← (hstab L hL (fun _ hx => hcontains (Or.inl hx)) hstable).2]
  exact setIntegral_eq_integral_of_ae_compl_eq_zero (Filter.Eventually.of_forall fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hcontains (Or.inr hx')))

set_option maxHeartbeats 1800000 in
private theorem shahidiTwistedPair_isOfWhittakerType
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation) (z : ℂ) :
    IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n ((T).shahidiTwistedPair z A.representation B.representation 0)
        ((T).shahidiTwistedPair z A.representation B.representation 1)) := by
  have hA' := (isOfWhittakerType_twist_iff (standardCharacter ψ m)
    ((T).determinantComplexPower (m + 1) (z / 2)) A.representation
    ((T).isOpen_ker_determinantComplexPower (m + 1) (z / 2))
    (determinantComplexPower_upperUnipotent F (m + 1) (z / 2))).mpr
      (isOfWhittakerType_of_isGeneric F hA)
  have hB' := (isOfWhittakerType_twist_iff (standardCharacter ψ n)
    ((T).determinantComplexPower (n + 1) (-(z / 2))) B.representation
    ((T).isOpen_ker_determinantComplexPower (n + 1) (-(z / 2)))
    (determinantComplexPower_upperUnipotent F (n + 1) (-(z / 2)))).mpr
      (isOfWhittakerType_of_isGeneric F hB)
  exact twoBlockInduced_isOfWhittakerType F ψ hA' hB'

set_option maxHeartbeats 4600000 in
/-- On a right half-plane, the unnormalized transposition integral relates
the ordered stabilized Jacquet integrals by the signed local coefficient. -/
theorem leviJacquetPairCoefficient_halfPlane
    (ν : AdditiveHaarMeasure F.Carrier) (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation)
    (ℓA : glFunctionals ψ m A.representation) (ℓB : glFunctionals ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0)
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (μ' : Measure Mat') [μ'.IsAddHaarMeasure]
    (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (hω : ∀ i, Classification.HasScalarCharacter (πAB i).representation GeneralLinear.scalar (ω i))
    (C : RatFunc ℂ)
    (hC : (T).IsLeviShahidiLocalCoefficientFor A.representation B.representation ψ
      (rectangularMeasure ν (n + 1) (m + 1)) μ μ' ℓA.val ℓB.val C) :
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
  have hπ (i : Fin 2) :
      Representation.IsIrreducible (πAB i).representation ∧ (πAB i).IsAdmissible := by
    fin_cases i
    · exact ⟨hA.1, hA.2.1⟩
    · exact ⟨hB.1, hB.2.1⟩
  let := ν.isAddHaar
  have hν : SigmaFinite ν.measure := inferInstance
  obtain ⟨P, hP⟩ := Unnormalized.exists_unnormalizedPresentation_positive F (m := m + 1 + n)
    D τ πAB ν.measure hπ
  obtain ⟨J, hJ, _, _⟩ := exists_analyticLeviSourceJacquet F m n A B ψ ℓA ℓB hψ
    hA hB hℓA hℓB μ
  obtain ⟨J', hJ', _, _⟩ := exists_analyticLeviSourceJacquet F n m B A ψ ℓB ℓA hψ
    hB hA hℓB hℓA μ'
  obtain ⟨R, hR⟩ := leviCoefficientEquation_halfPlane A B ν hν hω ψ
    (shahidiTwistedPair_isOfWhittakerType A B ψ hA hB)
    (fun z => shahidiTwistedPair_isOfWhittakerType B A ψ hB hA (-z))
    ℓA ℓB hℓA hℓB μ μ' J
    (fun z => balancedJacquet_agreesWithCell A B ψ ℓA.val ℓB.val μ z (J z) (hJ z))
    J' (fun z => balancedJacquet_agreesWithCell B A ψ ℓB.val ℓA.val μ' z (J' z) (hJ' z))
    P hP C hC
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
  obtain rfl := IsIntertwiningIntegral.unique hM (hc s hinv).2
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

end Langlands.Shahidi
