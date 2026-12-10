import Langlands.Representation.NormalizedIntertwining.CocycleLeviOpposite
import Langlands.Representation.Shahidi.JacquetStagesFactorEvaluation

/-! # Levi-stabilized Jacquet functionals at two-block parameters -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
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

private def twistedPairBlockEquiv (s : Fin 2 → ℂ) :
    ∀ i, (twistedBlocks T D πAB s i).representation.Equiv
      (pairFamily πA[s 0] πB[s 1] i) :=
  Fin.cases (Representation.Equiv.refl _) (Fin.cases (Representation.Equiv.refl _) finZeroElim)

set_option maxHeartbeats 850000 in
/-- The two-parameter induction in the ordered product of its twisted factors. -/
def twistedPairSourceEquiv (s : Fin 2 → ℂ) :
    (induced T D πAB s).representation.Equiv
      (twoBlockInduced F m n πA[s 0] πB[s 1]) :=
  (T).normalizedProductInducedEquiv D (twistedPairBlockEquiv A B s)

set_option maxHeartbeats 1200000 in
private theorem twistedPairTensorEquiv_apply (s : Fin 2 → ℂ) (z : ℂ)
    (v : BlockTensor T D πAB) :
    PiTensorProduct.congr (fun i => (twistedPairBlockEquiv A B s i).toLinearEquiv) v =
      balancedShahidiSourceTensorEquiv T ha hb A B z v := by
  let e : BlockTensor T D πAB ≃ₗ[ℂ] PiTensorProduct ℂ (pairCarrier A B) :=
    PiTensorProduct.congr (fun i => (twistedPairBlockEquiv A B s i).toLinearEquiv)
  have he : e.toLinearMap = (balancedShahidiSourceTensorEquiv T ha hb A B z).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro w
    change e (PiTensorProduct.tprod ℂ w) =
      balancedShahidiSourceTensorEquiv T ha hb A B z (PiTensorProduct.tprod ℂ w)
    refine Eq.trans ?_ (balancedShahidiSourceTensorEquiv_tprod T ha hb A B z w).symm
    refine (PiTensorProduct.congr_tprod
      (fun i => (twistedPairBlockEquiv A B s i).toLinearEquiv) w).trans ?_
    apply congrArg (fun x => PiTensorProduct.tprod ℂ x)
    funext i
    fin_cases i <;> rfl
  exact DFunLike.congr_fun he v

set_option maxHeartbeats 850000 in
private theorem inducedEval_extendParameter_of_commonShift {s t : Fin 2 → ℂ} (c : ℂ)
    (ht : ∀ i, t i = s i + c) (f : induced T D πAB s)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier)
    (hg : (T).determinantNorm _ g = 1) :
    inducedEval (extendParameterEquiv πAB s t f) g = inducedEval f g := by
  obtain rfl : t = fun i => s i + c := funext ht
  change inducedEval (inducedCenterShiftEquiv (π := πAB) s c f) g = inducedEval f g
  rw [inducedEval_centerShift, (T).determinantComplexPower_apply, hg]
  simp

set_option maxHeartbeats 1200000 in
/-- Balancing the exponents leaves the ordered tensor evaluation at a Jacquet
cell point unchanged. -/
theorem balancedShahidiSourceEval_twoBlockCellPoint (s : Fin 2 → ℂ)
    (f : induced T D πAB s) (x : Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier) :
    (T).shahidiSourceEval ha hb (s 0 - s 1) A.representation B.representation
        (balancedShahidiSourceEquiv T ha hb A B (s 0 - s 1)
          (extendParameterEquiv πAB s (balancedTwoBlockParameter (s 0 - s 1)) f))
        (twoBlockCellPoint F m n x) =
      twoBlockEval F m n πA[s 0] πB[s 1] (twistedPairSourceEquiv A B s f)
        (twoBlockCellPoint F m n x) := by
  rw [balancedShahidiSourceEquiv_eval,
    inducedEval_extendParameter_of_commonShift A B _
      (balancedTwoBlockParameter_shift s) f _ (determinantNorm_twoBlockCellPoint F x)]
  exact (twistedPairTensorEquiv_apply A B s (s 0 - s 1) _).symm

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

set_option maxHeartbeats 1400000 in
/-- The balanced source functional computes the stabilized Jacquet integral
of the same section at arbitrary two-block parameters. -/
theorem hasLeviJacquetIntegral_leviSourceFunctional
    (ℓA : A →ₗ[ℂ] ℂ) (ℓB : B →ₗ[ℂ] ℂ)
    (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      ((T).shahidiSource ha hb z A.representation B.representation))
    (hJ : ∀ z, (T).IsLeviSourceJacquetFunctional z A.representation B.representation ψ
      ℓA ℓB μ (J z).val)
    (s : Fin 2 → ℂ) (f : induced T D πAB s) :
    HasLeviJacquetIntegral m n ψ (pairFunctional ℓA ℓB) μ
      (twoBlockEval F m n πA[s 0] πB[s 1] (twistedPairSourceEquiv A B s f))
      (leviSourceFunctional A B ψ J s f) := by
  let f₀ := balancedShahidiSourceEquiv T ha hb A B (s 0 - s 1)
    (extendParameterEquiv πAB s (balancedTwoBlockParameter (s 0 - s 1)) f)
  apply HasActionStableIntegral.congr (hJ (s 0 - s 1) f₀)
  intro x
  rw [jacquetIntegrand_apply, jacquetIntegrand_apply]
  exact congrArg (fun v => intertwiningJacquetKernel m n ψ x * pairFunctional ℓA ℓB v)
    (balancedShahidiSourceEval_twoBlockCellPoint A B s f x)

set_option maxHeartbeats 1400000 in
/-- The target functional computes the stabilized Jacquet integral of the
exchanged section, in the reversed order of the twisted factors. -/
theorem hasLeviJacquetIntegral_leviTargetFunctional
    (ℓA : A →ₗ[ℂ] ℂ) (ℓB : B →ₗ[ℂ] ℂ)
    (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
    (J : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      ((T).shahidiSource hb ha z B.representation A.representation))
    (hJ : ∀ z, (T).IsLeviSourceJacquetFunctional z B.representation A.representation ψ
      ℓB ℓA μ (J z).val)
    (s : Fin 2 → ℂ) (g : induced T (permutedShape D τ) (permutedBlocks τ πAB)
      (permutedParameter (B := D) τ s)) :
    HasLeviJacquetIntegral n m ψ (pairFunctional ℓB ℓA) μ
      (twoBlockEval F n m πB[s 1] πA[s 0]
        (twistedPairSourceEquiv B A (exchangedParameter s) (exchangedVector A B s g)))
      (leviTargetFunctional A B ψ J s g) := by
  rw [← leviSourceFunctional_exchangedVector]
  have h := hasLeviJacquetIntegral_leviSourceFunctional B A ψ ℓB ℓA μ J hJ
    (exchangedParameter s) (exchangedVector A B s g)
  exact h

end Langlands.Shahidi
