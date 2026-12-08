import Langlands.Representation.Shahidi.LocalCoefficientCharacterChangeWeights
import Langlands.Representation.Shahidi.LeviJacquetCoordinateTransport

/-! # Change of additive character for Shahidi's local coefficient -/

noncomputable section

namespace Langlands.Shahidi.LocalCoefficientCharacterChange

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg
open LeviJacquetCoordinateTransport
open scoped NNReal TensorProduct

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "td" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (td).topology
private local instance : ValuativeRel F.Carrier := (td).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (td).localField
private local instance : SecondCountableTopology F.Carrier := (td).secondCountableTopology
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ω₁ ω₂ : F.Carrierˣ →* ℂˣ)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (a : F.Carrierˣ)

local notation "hm" => Nat.add_one_pos m
local notation "hn" => Nat.add_one_pos n
local notation "d" => characterChangeElement a (m + 1 + n)

private theorem pairFunctional_changed_blocks
    (hω : Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω₂)
    (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ n π₂)
    (g : (twoBlocks (m + 1) (n + 1) hm hn).Levi F.Carrier)
    (hg₁ : g 0 = (characterChangeElement a m)⁻¹)
    (hg₂ : g 1 = (raisedDiagonal a n (m + 1))⁻¹)
    (v : PiTensorProduct ℂ (pairCarrier V₁ V₂)) :
    pairFunctional (characterChangeFunctional ψ π₁ a ℓ₁).val
      (characterChangeFunctional ψ π₂ a ℓ₂).val
      ((twoBlocks (m + 1) (n + 1) hm hn).blockTensor (pairFamily π₁ π₂) g v) =
        (((ω₂ a : ℂˣ) : ℂ) ^ (m + 1))⁻¹ * pairFunctional ℓ₁.val ℓ₂.val v := by
  have h₁ (x : V₁) : (characterChangeFunctional ψ π₁ a ℓ₁).val (π₁ (g 0) x) = ℓ₁.val x := by
    rw [hg₁, characterChangeFunctional_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply]
  have h₂ (x : V₂) : (characterChangeFunctional ψ π₂ a ℓ₂).val (π₂ (g 1) x) =
      (((ω₂ a : ℂˣ) : ℂ) ^ (m + 1))⁻¹ * ℓ₂.val x := by
    rw [hg₂, characterChangeFunctional_apply, ← Module.End.mul_apply, ← map_mul, raisedDiagonal,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, ← map_inv, hω, map_smul]
    simp only [map_inv, map_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, smul_eq_mul]
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    let x : V₁ := v 0
    let y : V₂ := v 1
    have he : PiTensorProduct.tprod ℂ v = pairTensor x y := by
      unfold pairTensor
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [he, map_smul, map_smul, map_smul, blockTensor_pairTensor hm hn π₁ π₂ g x y,
      pairFunctional_pairTensor, pairFunctional_pairTensor, h₁, h₂]
    simp only [smul_eq_mul]
    ring
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw, mul_add]

variable (s : ℂ)
  (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ n π₂)

/-- The change of character and diagonal right translation for the original
Jacquet integral with Levi-normalized stabilization. -/
theorem sourceJacquet_change
    (hω : Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω₂)
    (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μ.IsAddHaarMeasure]
    (f : (td).ShahidiSourceSpace hm hn s π₁ π₂) (z : ℂ)
    (h : HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁.val ℓ₂.val) μ
      ((td).shahidiSourceEval hm hn s π₁ π₂ ((td).shahidiSource hm hn s π₁ π₂ d f)) z) :
    HasLeviJacquetIntegral m n (ψ.scale a)
      (pairFunctional (characterChangeFunctional ψ π₁ a ℓ₁).val
        (characterChangeFunctional ψ π₂ a ℓ₂).val) μ
      ((td).shahidiSourceEval hm hn s π₁ π₂ f)
      ((jacquetWeight td a m n s * (((ω₂ a : ℂˣ) : ℂ) ^ (m + 1))⁻¹) * z) := by
  have hscale := HasActionStableIntegral.smul_measure_nnreal h (rectangularScale td a n m)
  rw [← map_upperCoordinates td a n m μ] at hscale
  have htransport := hasActionStableIntegral_comp_upperCoordinates a n m hscale
  have hweighted := htransport.smul
    (inductionWeight td a m n s * (((ω₂ a : ℂˣ) : ℂ) ^ (m + 1))⁻¹)
  change HasActionStableIntegral _ _ _ _
  convert hweighted using 1
  · funext X
    rw [jacquetIntegrand_apply, intertwiningJacquetKernel_scale, sourceWeyl_radical]
    let g := (twoBlockLeviEquiv hm hn F.Carrier).symm
      ((characterChangeElement a m)⁻¹, (raisedDiagonal a n (m + 1))⁻¹)
    let q := (twoBlocks (m + 1) (n + 1) hm hn).leviInParabolic F.Carrier g
    have hq : (q : GeneralLinear (m + 1 + (n + 1)) F.Carrier) =
        blockSum ((characterChangeElement a m)⁻¹, (raisedDiagonal a n (m + 1))⁻¹) := by
      rw [BlockShape.leviInParabolic_val, twoBlocks_leviEmbedding]
      rfl
    rw [← hq, (td).shahidiSource_covariant]
    simp only [q, BlockShape.leviProjection_section, map_smul,
      pairFunctional_changed_blocks F π₁ π₂ ω₂ ψ a hω ℓ₁ ℓ₂ g rfl rfl,
      Pi.smul_apply, Function.comp_apply, jacquetIntegrand_apply, (td).shahidiSource_apply]
    change _ * (inductionWeight td a m n s • _) = _
    simp only [upperCoordinates, smul_eq_mul]
    ring
  · unfold jacquetWeight
    simp only [smul_eq_mul]
    ring

set_option maxHeartbeats 600000 in
/-- The same transformation for the swapped Jacquet integral. -/
theorem targetJacquet_change
    (hω : Classification.HasGLCentralCharacter F.Carrier (m + 1) π₁ ω₁)
    (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) [μ.IsAddHaarMeasure]
    (f : (td).ShahidiTargetSpace hm hn s π₁ π₂) (z : ℂ)
    (h : HasLeviSwappedJacquetIntegral m n ψ (pairFunctional ℓ₂.val ℓ₁.val) μ
      ((td).shahidiTargetEval hm hn s π₁ π₂ ((td).shahidiTarget hm hn s π₁ π₂ d f)) z) :
    HasLeviSwappedJacquetIntegral m n (ψ.scale a)
      (pairFunctional (characterChangeFunctional ψ π₂ a ℓ₂).val
        (characterChangeFunctional ψ π₁ a ℓ₁).val) μ
      ((td).shahidiTargetEval hm hn s π₁ π₂ f)
      ((jacquetWeight td a n m (-s) * (((ω₁ a : ℂˣ) : ℂ) ^ (n + 1))⁻¹) * z) := by
  have hscale := HasActionStableIntegral.smul_measure_nnreal h (rectangularScale td a m n)
  rw [← map_upperCoordinates td a m n μ] at hscale
  have htransport := hasActionStableIntegral_comp_upperCoordinates a m n hscale
  have hweighted := htransport.smul
    (inductionWeight td a n m (-s) * (((ω₁ a : ℂˣ) : ℂ) ^ (n + 1))⁻¹)
  change HasActionStableIntegral _ _ _ _
  convert hweighted using 1
  · funext X
    rw [swappedJacquetIntegrand_apply, upperJacquetKernel_scale, targetWeyl_radical]
    let g := (twoBlockLeviEquiv hn hm F.Carrier).symm
      ((characterChangeElement a n)⁻¹, (raisedDiagonal a m (n + 1))⁻¹)
    let q := (twoBlocks (n + 1) (m + 1) hn hm).leviInParabolic F.Carrier g
    have hq : (q : GeneralLinear (n + 1 + (m + 1)) F.Carrier) =
        blockSum ((characterChangeElement a n)⁻¹, (raisedDiagonal a m (n + 1))⁻¹) := by
      rw [BlockShape.leviInParabolic_val, twoBlocks_leviEmbedding]
      rfl
    rw [← hq, (td).shahidiTarget_covariant_swapRank]
    have hproj : (twoBlocks (n + 1) (m + 1) hn hm).leviProjection F.Carrier q = g := by
      simp [q]
    rw [hproj, map_smul]
    have ht (v : PiTensorProduct ℂ (pairCarrier V₂ V₁)) :
        pairFunctional (characterChangeFunctional ψ π₂ a ℓ₂).val
          (characterChangeFunctional ψ π₁ a ℓ₁).val
          ((swappedTwoBlocks (m + 1) (n + 1) hm hn).blockTensor (pairFamily π₂ π₁) g v) =
          (((ω₁ a : ℂˣ) : ℂ) ^ (n + 1))⁻¹ * pairFunctional ℓ₂.val ℓ₁.val v :=
      pairFunctional_changed_blocks F π₂ π₁ ω₁ ψ a hω ℓ₂ ℓ₁ g rfl rfl v
    rw [ht]
    simp only [Pi.smul_apply, Function.comp_apply, swappedJacquetIntegrand_apply,
      (td).shahidiTarget_apply]
    have hs : ((↑(m + 1) : ℂ) - s) / 2 = (-s + (m + 1 : ℕ)) / 2 := by ring
    have hs' : (s - (↑(n + 1) : ℂ)) / 2 = -((-s + (n + 1 : ℕ)) / 2) := by ring
    rw [hs, hs']
    change _ * (inductionWeight td a n m (-s) • (_ : ℂ)) = _
    simp only [upperCoordinates, smul_eq_mul]
    ring
  · unfold jacquetWeight
    simp only [smul_eq_mul]
    ring

end Langlands.Shahidi.LocalCoefficientCharacterChange
