import Langlands.Representation.NormalizedIntertwining.CocycleShahidiSource
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTwoBlock
import Langlands.Representation.NormalizedIntertwining.UnnormalizedRepresentation
import Langlands.Representation.Plancherel.NestedStandardIntertwiningIntegral
import Langlands.Representation.Plancherel.StandardIntertwiningAmbientTwist

/-! # The two-block weak integral in Shahidi's induced representations -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance shahidiIntegralTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance shahidiIntegralTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T₀
local instance shahidiIntegralMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance shahidiIntegralNonarchimedeanGroup (r : ℕ) : NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean r

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (π₀ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear m F.Carrier))
    (π₁ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier))

local notation "B₀" => Shahidi.twoBlocks m n hm hn
local notation "π" => Classification.twoBlockFactors hm hn π₀ π₁

/-- At the parameter zero the Levi tensor representation is the untwisted block tensor. -/
private theorem leviTensor_zero :
    (leviTensor T₀ B₀ π 0).representation =
      BlockShape.blockTensor B₀ (fun i => (π i).representation) := by
  change BlockShape.blockTensor B₀ (fun i => (twistedBlocks T₀ B₀ π 0 i).representation) = _
  congr 1
  funext i
  change Langlands.twist
    (F.canonicalTopologicalData.determinantComplexPower (BlockShape.size B₀ i) 0)
    (π i).representation = _
  rw [F.canonicalTopologicalData.determinantComplexPower_zero, Langlands.twist_one]

set_option maxHeartbeats 900000 in
/-- The coefficient equivalence of the balanced line intertwines the untwisted Levi tensor
representation with Shahidi's pair representation. -/
private def shahidiUntwistedLeviEquiv (z : ℂ) :
    (leviTensor T₀ B₀ π 0).representation.Equiv
      (Shahidi.pairRepresentation hm hn π₀.representation π₁.representation) :=
  Representation.Equiv.mk (balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z) (fun l => by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    let e := balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z
    change e ((leviTensor T₀ B₀ π 0).representation l (PiTensorProduct.tprod ℂ v)) =
      Shahidi.pairRepresentation hm hn π₀.representation π₁.representation l
        (e (PiTensorProduct.tprod ℂ v))
    have hv : (leviTensor T₀ B₀ π 0).representation l (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ (fun i => (π i).representation (l i) (v i)) := by
      rw [leviTensor_zero]
      exact BlockShape.blockTensor_tprod _ _ _ _
    calc
      _ = e (PiTensorProduct.tprod ℂ (fun i => (π i).representation (l i) (v i))) :=
        congrArg e hv
      _ = Shahidi.pairTensor (π₀.representation (l 0) (v 0)) (π₁.representation (l 1) (v 1)) :=
        balancedShahidiSourceTensorEquiv_tprod T₀ hm hn π₀ π₁ z _
      _ = _ := (Shahidi.blockTensor_pairTensor hm hn π₀.representation π₁.representation l
        (v 0) (v 1)).symm.trans
          (congrArg (Shahidi.pairRepresentation hm hn π₀.representation π₁.representation l)
            (balancedShahidiSourceTensorEquiv_tprod T₀ hm hn π₀ π₁ z v).symm))

set_option maxHeartbeats 1100000 in
/-- A weak integral for the embedded inducing representation at the balanced parameter is
carried by the coefficient equivalence to a weak integral for Shahidi's pair
representation. -/
private theorem hasIntegral_shahidiPair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {z : ℂ} {f : X → BlockTensor T₀ B₀ π} {v : BlockTensor T₀ B₀ π}
    (h : SmoothWeakIntegral.HasIntegral
      (embeddedInducing T₀ B₀ π (balancedTwoBlockParameter z)).representation μ f v) :
    SmoothWeakIntegral.HasIntegral
      (Shahidi.pairRepresentation hm hn π₀.representation π₁.representation) μ
      (fun x => balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z (f x))
      (balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z v) := by
  let a := balancedTwoBlockParameter z
  let χ := Unnormalized.parameterMap F B₀ (parameterPoint T₀ a)
  let e := Unnormalized.embeddedInducingTwistEquiv F B₀ π a
  have hχ : IsOpen (χ.val.toMonoidHom.ker : Set (BlockShape.leviSubgroup B₀ F.Carrier)) :=
    unramifiedCharacter_isOpen_ker (Unnormalized.leviNorms F B₀) χ
  have ht := h.map e.toIntertwiningMap
  change SmoothWeakIntegral.HasIntegral
    (Langlands.twist χ.val.toMonoidHom (Unnormalized.inducingAction F B₀ π 0)) μ f v at ht
  have h₀ := (SmoothWeakIntegral.hasIntegral_twist_iff
    (Unnormalized.inducingAction F B₀ π 0) μ χ.val.toMonoidHom hχ).mp ht
  let eL := (BlockShape.leviEquivContinuous B₀ F.Carrier).symm
  have hL := (SmoothWeakIntegral.hasIntegral_comp_continuousMulEquiv_iff
    (leviTensor T₀ B₀ π 0).representation eL μ f v).mp h₀
  exact hL.map (shahidiUntwistedLeviEquiv hm hn π₀ π₁ z).toIntertwiningMap

set_option maxHeartbeats 1700000 in
/-- On the balanced parameter line the convergent signed intertwiner gives
Shahidi's unsigned weak integral with the rectangular product measure.
The lift contributes the displayed central-character factor. -/
theorem signedIntertwiningIntegral_to_shahidi
    (ν : AdditiveHaarMeasure F.Carrier) (hν : SigmaFinite ν.measure)
    {ω : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : ∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i))
    (z : ℂ) :
    let τ := Equiv.swap (0 : Fin 2) 1
    let a := balancedTwoBlockParameter z
    ∀ {A : InducedMap T₀ B₀ π a (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ a)},
      IsIntertwiningIntegral (T := T₀) (B := B₀) ν.measure τ π a A →
      ∀ f : induced T₀ B₀ π a,
        Shahidi.HasIntertwiningIntegral m n
          (Shahidi.pairRepresentation hm hn π₀.representation π₁.representation)
          (rectangularMeasure ν n m)
          (F.canonicalTopologicalData.shahidiSourceEval hm hn z π₀.representation π₁.representation
            (balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z f))
          (fun g => (((ω 0 (-1) : ℂ) ^ n)⁻¹) • Shahidi.pairFlip.symm
            (F.canonicalTopologicalData.shahidiTargetEval hm hn z π₀.representation π₁.representation
              (balancedShahidiTargetEquiv T₀ hm hn π₀ π₁ z (A f)) g)) := by
  intro τ a A hA f g
  have hi := intertwiningIntegral_twoBlocks hm hn (T := T₀) ν hν π hω a (A := A) hA f g
  have hj := hasIntegral_shahidiPair hm hn π₀ π₁ (rectangularMeasure ν n m) (z := z) hi
  let e := balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z
  let x := inducedEval (T := T₀) (B := permutedShape B₀ τ) («π» := permutedBlocks τ π)
    (s := permutedParameter τ a) (A f) g
  have hflip : e ((tensorReindex (T := T₀) (B := B₀) π τ).symm x) =
      Shahidi.pairFlip.symm (balancedShahidiTargetTensorEquiv T₀ hm hn π₀ π₁ z x) := by
    apply Shahidi.pairFlip.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (balancedShahidiTargetTensorEquiv_reindex T₀ hm hn π₀ π₁ z
      ((tensorReindex (T := T₀) (B := B₀) π τ).symm x)).symm.trans
        (congrArg (balancedShahidiTargetTensorEquiv T₀ hm hn π₀ π₁ z) (LinearEquiv.apply_symm_apply _ _))
  let f' := F.canonicalTopologicalData.shahidiSourceEval hm hn z
    π₀.representation π₁.representation (balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z f)
  let y := F.canonicalTopologicalData.shahidiTargetEval hm hn z π₀.representation π₁.representation
    (balancedShahidiTargetEquiv T₀ hm hn π₀ π₁ z (A f)) g
  let c := ((ω 0 (-1) : ℂ) ^ n)⁻¹
  have hf' : (fun Y => e (Shahidi.intertwiningIntegrand m n g (inducedEval f) Y)) =
      Shahidi.intertwiningIntegrand m n g f' := by
    funext Y
    exact (balancedShahidiSourceEquiv_eval T₀ hm hn π₀ π₁ z f
      (Shahidi.blockWeyl m n F.Carrier * Shahidi.intertwiningUnipotent m n F.Carrier Y * g)).symm
  have hy : y = balancedShahidiTargetTensorEquiv T₀ hm hn π₀ π₁ z x :=
    balancedShahidiTargetEquiv_eval T₀ hm hn π₀ π₁ z (A f) g
  have hv : e (c • (tensorReindex π τ).symm x) = c • Shahidi.pairFlip.symm y :=
    (map_smul e c _).trans (congrArg (fun w => c • w)
      (hflip.trans (congrArg Shahidi.pairFlip.symm hy.symm)))
  exact (congrArg₂ (SmoothWeakIntegral.HasIntegral
    (Shahidi.pairRepresentation hm hn π₀.representation π₁.representation)
    (rectangularMeasure ν n m)) hf' hv).mp hj

end Langlands.NormalizedIntertwining
