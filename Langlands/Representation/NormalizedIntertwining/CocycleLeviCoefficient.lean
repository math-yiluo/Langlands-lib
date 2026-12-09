import Langlands.Representation.NormalizedIntertwining.CocycleLeviJacquetValue
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiIntegral
import Langlands.Representation.Shahidi.TargetSwapTransport

/-! # The local-coefficient equation as a relation of Whittaker functionals

On the balanced parameter line, a Levi-stabilized local-coefficient equation for the
convergent signed intertwiner becomes a relation between the extended Jacquet functional of
the source and the extended Jacquet functional of the exchanged pair. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory Plancherel RankinSelberg
open Jacquet.Localization RankinSelberg.TwoBlockDeformation

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance leviCoefficientTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance leviCoefficientValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance leviCoefficientLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance leviCoefficientT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance leviCoefficientSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance leviCoefficientMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance leviCoefficientBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩
local instance leviCoefficientNonarchimedeanGroup (r : ℕ) :
    NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean r

variable {m n : ℕ}
    (π₀ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁

/-- Rescaling and flipping the tensor factors of the function inside a Levi-stabilized
swapped Jacquet integral: if the integrand of `g ↦ k • pairFlip⁻¹ (B g)` for `ℓ₁ ⊗ ℓ₂` has
stable value `w` and `k ≠ 0`, the integrand of `B` for `ℓ₂ ⊗ ℓ₁` has stable value `k⁻¹ w`. -/
theorem hasActionStableIntegral_swapped_of_smul_pairFlip_symm
    {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
    {B : GeneralLinear (m + 1 + (n + 1)) F.Carrier →
      PiTensorProduct ℂ (Shahidi.pairCarrier V₂ V₁)} {k w : ℂ} (hk : k ≠ 0)
    (h : HasActionStableIntegral
      (upperUnipotent (m + 1) F.Carrier × upperUnipotent (n + 1) F.Carrier) μ
      (Shahidi.swappedJacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (fun g => k • Shahidi.pairFlip.symm (B g))) w) :
    HasActionStableIntegral
      (upperUnipotent (m + 1) F.Carrier × upperUnipotent (n + 1) F.Carrier) μ
      (Shahidi.swappedJacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₂ ℓ₁) B) (k⁻¹ * w) := by
  refine (h.smul k⁻¹).congr fun a => ?_
  simp only [Pi.smul_apply, Shahidi.swappedJacquetIntegrand_apply, map_smul, smul_eq_mul,
    Shahidi.pairFunctional_pairFlip_symm]
  rw [mul_left_comm, inv_mul_cancel_left₀ hk]

/-- The exchanged-pair evaluation of the transported target vector is the target evaluation
at the rank-swapped argument. -/
theorem twoBlockEval_shahidiTargetSwap (z : ℂ)
    (X : F.canonicalTopologicalData.ShahidiTargetSpace (Nat.succ_pos m) (Nat.succ_pos n) z
      π₀.representation π₁.representation)
    (g : GeneralLinear (n + 1 + (m + 1)) F.Carrier) :
    twoBlockEval F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 1)
        (F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m) (Nat.succ_pos n) z
          π₀.representation π₁.representation X) g =
      F.canonicalTopologicalData.shahidiTargetEval (Nat.succ_pos m) (Nat.succ_pos n) z
        π₀.representation π₁.representation X (Shahidi.swapRank (m + 1) (n + 1) F.Carrier g) :=
  rfl

set_option maxHeartbeats 2500000 in
/-- Source side in the Shahidi presentation: a Levi-stabilized Jacquet integral of the Shahidi
section of `f` is the value at `f` of a Whittaker functional `J` of the twisted source agreeing
with the scalar Jacquet integral on cell vectors. -/
theorem shahidiLeviJacquet_eq_of_cell (ψ : UnitaryAdditiveCharacter F.Carrier) (z : ℂ)
    (hW : RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)))
    (ℓ₀ : glFunctionals ψ m π₀.representation) (ℓ₁ : glFunctionals ψ n π₁.representation)
    (hℓ₀ : ℓ₀.val ≠ 0) (hℓ₁ : ℓ₁.val ≠ 0)
    (μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μJ.IsAddHaarMeasure]
    (J : glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation π₁.representation))
    (hJ : ∀ f : twoBlockCellSubmodule F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1),
      J.val f.val = ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val)
        (twoBlockEval F m n (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1) f.val) X ∂μJ)
    (f : F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
      π₁.representation) {w : ℂ}
    (hf : HasActionStableIntegral
      (upperUnipotent (n + 1) F.Carrier × upperUnipotent (m + 1) F.Carrier) μJ
      (Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val)
        (F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
          π₁.representation f)) w) :
    w = J.val f := by
  have hπ₀ : IsSmooth (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0) :=
    (isSmooth_twist_iff _ π₀.representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (m + 1) (z / 2))).mpr π₀.isSmooth
  have hπ₁ : IsSmooth (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1) :=
    (isSmooth_twist_iff _ π₁.representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (n + 1) (-(z / 2)))).mpr π₁.isSmooth
  exact leviJacquet_eq_of_cell hπ₀ hπ₁ hW ℓ₀.val
    (twistFunctional _ _ _ (RankinSelberg.determinantComplexPower_upperUnipotent F (m + 1) (z / 2))
      π₀.representation ℓ₀).property ℓ₁.val
    (twistFunctional _ _ _
      (RankinSelberg.determinantComplexPower_upperUnipotent F (n + 1) (-(z / 2)))
      π₁.representation ℓ₁).property hℓ₀ hℓ₁ μJ J hJ hf

set_option maxHeartbeats 2500000 in
/-- Target side in the Shahidi presentation: a Levi-stabilized swapped Jacquet integral of the
target section of `X` is the value at the transported vector of a Whittaker functional `J'` of
the exchanged twisted source agreeing with the scalar Jacquet integral on cell vectors. -/
theorem shahidiLeviSwappedJacquet_eq_of_cell (ψ : UnitaryAdditiveCharacter F.Carrier) (z : ℂ)
    (hW' : RankinSelberg.IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 1)))
    (ℓ₀ : glFunctionals ψ m π₀.representation) (ℓ₁ : glFunctionals ψ n π₁.representation)
    (hℓ₀ : ℓ₀.val ≠ 0) (hℓ₁ : ℓ₁.val ≠ 0)
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) [μJ'.IsAddHaarMeasure]
    (J' : glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-z) π₁.representation
        π₀.representation))
    (hJ' : ∀ f : twoBlockCellSubmodule F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 1),
      J'.val f.val = ∫ X, Shahidi.jacquetIntegrand n m ψ (Shahidi.pairFunctional ℓ₁.val ℓ₀.val)
        (twoBlockEval F n m (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 1) f.val) X ∂μJ')
    (X : F.canonicalTopologicalData.ShahidiTargetSpace (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
      π₁.representation) {w : ℂ}
    (hf : HasActionStableIntegral
      (upperUnipotent (m + 1) F.Carrier × upperUnipotent (n + 1) F.Carrier) μJ'
      (Shahidi.swappedJacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁.val ℓ₀.val)
        (F.canonicalTopologicalData.shahidiTargetEval (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
          π₁.representation X)) w) :
    w = J'.val (F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
      π₁.representation X) := by
  have hπ₀' : IsSmooth (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 1) :=
    (isSmooth_twist_iff _ π₀.representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (m + 1) (-(-z / 2)))).mpr π₀.isSmooth
  have hπ₁' : IsSmooth (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0) :=
    (isSmooth_twist_iff _ π₁.representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (n + 1) (-z / 2))).mpr π₁.isSmooth
  exact leviSwappedJacquet_eq_of_cell hπ₀' hπ₁' hW' ℓ₀.val
    (twistFunctional _ _ _
      (RankinSelberg.determinantComplexPower_upperUnipotent F (m + 1) (-(-z / 2)))
      π₀.representation ℓ₀).property ℓ₁.val
    (twistFunctional _ _ _
      (RankinSelberg.determinantComplexPower_upperUnipotent F (n + 1) (-z / 2))
      π₁.representation ℓ₁).property hℓ₀ hℓ₁ μJ' J' hJ'
    (f := F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
      π₁.representation X)
    (B := F.canonicalTopologicalData.shahidiTargetEval (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
      π₁.representation X)
    (fun g => (twoBlockEval_shahidiTargetSwap π₀ π₁ z X g).symm) hf

set_option maxHeartbeats 2500000 in
/-- Balanced local-coefficient relation. Let `A` be the convergent signed intertwiner at the
balanced parameter of `z`, `J` the extended Jacquet functional of the source and `J'` that of
the exchanged pair at `-z`, both agreeing with the scalar Jacquet integrals on cell vectors.
If the Shahidi section of `f` satisfies the Levi-stabilized local-coefficient equation with
the constant `c`, then `ω₀(-1)^{-(n+1)} J'(A f) = c⁻¹ J(f)`, where `A f` is read in the source
of the exchanged pair. -/
theorem balancedLeviCoefficient_relation
    (ν : AdditiveHaarMeasure F.Carrier) (hν : SigmaFinite ν.measure)
    {ω : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : ∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i))
    (ψ : UnitaryAdditiveCharacter F.Carrier) (z : ℂ)
    (hW : RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)))
    (hW' : RankinSelberg.IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 1)))
    (ℓ₀ : glFunctionals ψ m π₀.representation) (ℓ₁ : glFunctionals ψ n π₁.representation)
    (hℓ₀ : ℓ₀.val ≠ 0) (hℓ₁ : ℓ₁.val ≠ 0)
    (μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μJ.IsAddHaarMeasure]
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) [μJ'.IsAddHaarMeasure]
    (J : glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation π₁.representation))
    (hJ : ∀ f : twoBlockCellSubmodule F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1),
      J.val f.val = ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val)
        (twoBlockEval F m n (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1) f.val) X ∂μJ)
    (J' : glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-z) π₁.representation
        π₀.representation))
    (hJ' : ∀ f : twoBlockCellSubmodule F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 1),
      J'.val f.val = ∫ X, Shahidi.jacquetIntegrand n m ψ (Shahidi.pairFunctional ℓ₁.val ℓ₀.val)
        (twoBlockEval F n m (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 1) f.val) X ∂μJ')
    {A : InducedMap T₀ B₀ π (balancedTwoBlockParameter z)
      (permutedBlocks (T := T₀) (B := B₀) (Equiv.swap (0 : Fin 2) 1) π)
      (permutedParameter (B := B₀) (Equiv.swap (0 : Fin 2) 1) (balancedTwoBlockParameter z))}
    (hA : IsIntertwiningIntegral (T := T₀) (B := B₀) ν.measure (Equiv.swap (0 : Fin 2) 1) π
      (balancedTwoBlockParameter z) A)
    (f : induced T₀ B₀ π (balancedTwoBlockParameter z)) (c : ℂ)
    (heq : ∃ (A'' : GeneralLinear (m + 1 + (n + 1)) F.Carrier → _) (w w' : ℂ),
      Shahidi.HasIntertwiningIntegral (m + 1) (n + 1)
          (Shahidi.pairRepresentation (Nat.succ_pos m) (Nat.succ_pos n) π₀.representation
            π₁.representation)
          (rectangularMeasure ν (n + 1) (m + 1))
          (F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
            π₁.representation (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n)
              π₀ π₁ z f)) A'' ∧
        HasActionStableIntegral
          (upperUnipotent (n + 1) F.Carrier × upperUnipotent (m + 1) F.Carrier) μJ
          (Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val)
            (F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
              π₁.representation (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m)
                (Nat.succ_pos n) π₀ π₁ z f))) w ∧
        HasActionStableIntegral
          (upperUnipotent (m + 1) F.Carrier × upperUnipotent (n + 1) F.Carrier) μJ'
          (Shahidi.swappedJacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val) A'')
          w' ∧
        w' = c⁻¹ * w) :
    ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ *
        J'.val (F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
          π₁.representation (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n)
            π₀ π₁ z (A f))) =
      c⁻¹ * J.val (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z f) := by
  obtain ⟨A'', w, w', hA'', hw, hw', rfl⟩ := heq
  have hsrc := shahidiLeviJacquet_eq_of_cell π₀ π₁ ψ z hW ℓ₀ ℓ₁ hℓ₀ hℓ₁ μJ J hJ _ hw
  -- the intertwining integral is the transported signed intertwiner
  have hbridge := signedIntertwiningIntegral_to_shahidi (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
    ν hν hω z hA f
  let := F.canonicalTopologicalData.leviTopologicalGroup
    (Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n))
  have hcof := F.canonicalTopologicalData.leviCompactOpenCofinal
    (Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n))
  have heqA := hA''.unique hcof (Shahidi.isSmooth_pairRepresentation _ _ π₀.isSmooth
    π₁.isSmooth) hbridge
  subst heqA
  -- the target value
  have hk0 : ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Units.ne_zero _))
  have hw'' := hasActionStableIntegral_swapped_of_smul_pairFlip_symm ψ ℓ₀.val ℓ₁.val μJ' hk0 hw'
  have htgt := shahidiLeviSwappedJacquet_eq_of_cell π₀ π₁ ψ z hW' ℓ₀ ℓ₁ hℓ₀ hℓ₁ μJ' J' hJ' _ hw''
  rw [← htgt, ← hsrc, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]

end Langlands.NormalizedIntertwining
