import Langlands.Representation.Shahidi.CoarsePairTargetSection

/-! # The Jacquet equation with one inducing factor kept fixed -/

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
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

open private mixedTwistPairFactors from Langlands.Representation.Shahidi.CoarsePairIntegral
open private mixedTwistPairFactors_apply from Langlands.Representation.Shahidi.CoarsePairSections
open private mixedTwistExchangedFactors mixedTwistExchangedFactors_apply
  from Langlands.Representation.Shahidi.CoarsePairTargetSection

private theorem twoBlockEval_eq_of_actions_eq {m n : ℕ}
    {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ σ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V}
    {π₂ σ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W}
    {f : TwoBlockInducedCarrier F m n π₁ π₂} {g : TwoBlockInducedCarrier F m n σ₁ σ₂}
    (h₁ : π₁ = σ₁) (h₂ : π₂ = σ₂) (h : HEq f g) :
    twoBlockEval F m n π₁ π₂ f = twoBlockEval F m n σ₁ σ₂ g := by
  subst σ₁ σ₂
  rw [eq_of_heq h]

variable {m n : ℕ}
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))
  (s : ℂ)

local notation "D" => twoBlockShape m n
local notation "D'" => twoBlockShape n m
local notation "πAB" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B
local notation "w" => Equiv.swap (0 : Fin 2) 1
local notation "z[" t "]" => (![t, 0] : Fin 2 → ℂ)
local notation "πA[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (m + 1) t)
    (SmoothRep.representation A)
local notation "πB" => SmoothRep.representation B
local notation "πB₀" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (n + 1) 0)
    (SmoothRep.representation B)
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier
local notation "Mat'" => Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier

set_option maxHeartbeats 850000 in
/-- The literal source at parameters \((s,0)\), with the fixed factor
presented by its original action. -/
def mixedPairSourceSection (f : induced T D πAB z[s]) : TwoBlockInducedCarrier F m n πA[s] πB :=
  (T).normalizedProductInducedEquiv D (mixedTwistPairFactors F A B s) f

set_option maxHeartbeats 850000 in
/-- The literal exchanged target at parameters \((s,0)\), with the fixed
factor presented by its original action. -/
def mixedPairTargetSection
    (g : induced T (permutedShape D w) (permutedBlocks (B := D) w πAB)
      (permutedParameter (B := D) w z[s])) :
    TwoBlockInducedCarrier F n m πB πA[s] :=
  (T).normalizedProductInducedEquiv D' (mixedTwistExchangedFactors F A B s)
    (exchangedVector A B z[s] g)

set_option maxHeartbeats 850000 in
theorem mixedPairSourceSection_heq (f : induced T D πAB z[s]) :
    HEq (twistedPairSourceEquiv A B z[s] f) (mixedPairSourceSection F A B s f) := by
  exact (mixedTwistPairFactors_apply F A B s f).symm

set_option maxHeartbeats 850000 in
theorem mixedPairTargetSection_heq
    (g : induced T (permutedShape D w) (permutedBlocks (B := D) w πAB)
      (permutedParameter (B := D) w z[s])) :
    (by
      with_reducible_and_instances
        exact HEq (twistedPairTargetSection A B z[s] g) (mixedPairTargetSection F A B s g)
    : Prop) := by
  unfold twistedPairTargetSection mixedPairTargetSection
  exact (mixedTwistExchangedFactors_apply F A B s (exchangedVector A B z[s] g)).symm

private theorem mixedPair_fixedFactor_eq : πB₀ = πB := by
  rw [PadicField.TopologicalData.determinantComplexPower_zero, Langlands.twist_one]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
/-- On a right half-plane, the unnormalized integral for the exchange
of a varying factor and a fixed factor satisfies the signed Jacquet
equation in the models with the original action of the fixed factor. -/
theorem leviJacquetMixedPairCoefficient_halfPlane
    (ψ : UnitaryAdditiveCharacter F.Carrier)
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
    : Prop) := by
  obtain ⟨R, hR⟩ := leviJacquetPairCoefficient_halfPlane (F := F) A B ψ ν hψ hA hB ℓA ℓB
    hℓA hℓB μ μ' ω hω C hC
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

end Langlands.Shahidi
