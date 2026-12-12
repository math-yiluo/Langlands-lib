import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.HarmonicAnalysis.PadicRectangularHaarScalingProof
import Langlands.Representation.Shahidi.EqualBlockCell
import Langlands.Representation.Shahidi.EqualRankJacquetConvolution
import Langlands.Representation.Shahidi.JacquetTensorContraction
import Langlands.Representation.Shahidi.JacquetTruncationSymmetry

/-! # Fixed vectors in the equal-rank target Jacquet truncation -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped TensorProduct

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "r" => n + 1
local notation "hr" => Nat.succ_pos n
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "G₂" => GeneralLinear ((n + 1) + (n + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier
local notation "D" => twoBlocks r r hr hr

private local instance matrixBorel (n : ℕ) :
    BorelSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin (n + 1) → Fin (n + 1) → F.Carrier))

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (s : ℂ)

local notation "Ev" => PadicField.TopologicalData.shahidiTargetEval T hr hr s π₁ π₂

/-- The target lower-cell integrand after contracting the original first block. -/
def equalRankTargetLowerJacquetVector (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (A : (T).ShahidiTargetSpace hr hr s π₁ π₂) (Y : Mat) : V₂ :=
  (equalRankCornerCharacter F n ψ).complex (-Y) •
    pairTensorContractRight ℓ₁ (Ev A (lower r r F.Carrier Y))

set_option maxHeartbeats 2100000 in
private theorem equalRankTarget_contractRight_blockTensor
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (g : (D).Levi F.Carrier) (k : G)
    (hg₀ : @Eq G (g 0) k) (hg₁ : @Eq G (g 1) 1) (x : PiTensorProduct ℂ (pairCarrier V₂ V₁)) :
    pairTensorContractRight ℓ₁ ((D).blockTensor (pairFamily π₂ π₁) g x) =
      π₂ k (pairTensorContractRight ℓ₁ x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    let b : V₂ := v 0
    let a : V₁ := v 1
    have hv : PiTensorProduct.tprod ℂ v = pairTensor b a := by
      unfold pairTensor
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [hv, map_smul, blockTensor_pairTensor hr hr, hg₀, hg₁]
    simp only [map_smul, pairTensorContractRight_pairTensor, map_one, Module.End.one_apply]
  | add v w hv hw => simp only [map_add, hv, hw]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2700 in
private theorem equalRankTargetLower_eval_covariant
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (A : (T).ShahidiTargetSpace hr hr s π₁ π₂)
    (k : G) (hk : (T).determinantNorm r k = 1)
    (hfix : ∀ g : G₂, Ev A (g * blockSum (k⁻¹, 1)) = Ev A g) (Y : Mat) :
    pairTensorContractRight ℓ₁ (Ev A (lower r r F.Carrier (Y * (k⁻¹).val))) =
      π₂ k (pairTensorContractRight ℓ₁ (Ev A (lower r r F.Carrier Y))) := by
  let g := (twoBlockLeviEquiv hr hr F.Carrier).symm (k, 1)
  let q := (D).leviInParabolic F.Carrier g
  have hq : (q : G₂) = blockSum (k, 1) := by
    rw [BlockShape.leviInParabolic_val, twoBlocks_leviEmbedding]
    rfl
  have hproj : (D).leviProjection F.Carrier q = g := by simp [q]
  have hq' : swapRank r r F.Carrier (q : G₂) = blockSum (k, 1) := by
    rw [hq]
    apply Units.ext
    ext i j
    rfl
  have hd : (T).normalizedAbs k.val.det = 1 := by
    change (((T).determinantNorm r k : NNReal) : ℝ) = 1
    rw [hk]
    rfl
  have hb : (blockSum (k, 1) : G₂)⁻¹ = blockSum (k⁻¹, 1) := by
    rw [← map_inv]
    simp
  have hconj := blockSum_conjugate_lower k (1 : G) Y
  rw [hb, Units.val_one, Matrix.one_mul] at hconj
  have hC := (T).shahidiTarget_covariant_swapRank hr hr s π₁ π₂ A q
    (lower r r F.Carrier Y)
  rw [hq', hproj] at hC
  have hs : ((T).normalizedAbs k.val.det : ℂ) ^ ((((r : ℕ) : ℂ) - s) / 2) *
      ((T).normalizedAbs (1 : Mat).det : ℂ) ^ ((s - ((r : ℕ) : ℂ)) / 2) = 1 := by
    have h₁ : (T).normalizedAbs 1 = 1 := map_one (T).shahidiAbsoluteValue
    rw [hd, Matrix.det_one, h₁]
    simp
  have hC' : Ev A (blockSum (k, 1) * lower r r F.Carrier Y) =
      (D).blockTensor (pairFamily π₂ π₁) g (Ev A (lower r r F.Carrier Y)) := by
    change Ev A (blockSum (k, 1) * lower r r F.Carrier Y) =
      (((T).normalizedAbs k.val.det : ℂ) ^ ((((r : ℕ) : ℂ) - s) / 2) *
        ((T).normalizedAbs (1 : Mat).det : ℂ) ^ ((s - ((r : ℕ) : ℂ)) / 2)) • _ at hC
    rw [hs, one_smul] at hC
    exact hC
  rw [← hconj, hfix, hC']
  exact equalRankTarget_contractRight_blockTensor F n π₁ π₂ ℓ₁ g k rfl rfl _

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 3400 in
/-- For the right symmetries preserving the first column and the
truncation, the contracted integral is a fixed vector. Any two linear
functionals that agree on those fixed vectors give the same integral. -/
theorem equalRankTargetLowerTruncation_replaceFunctional
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ ℓ₂' : V₂ →ₗ[ℂ] ℂ)
    (A : (T).ShahidiTargetSpace hr hr s π₁ π₂)
    (K : Subgroup G) (hdet : ∀ k ∈ K, (T).determinantNorm r k = 1)
    (hcol : ∀ k ∈ K, ∀ i, k.val i 0 = (1 : Mat) i 0)
    (hfix : ∀ k ∈ K, ∀ g : G₂, Ev A (g * blockSum (k, 1)) = Ev A g)
    (L : OpenAddSubgroup Mat) (hLc : IsCompact (L : Set Mat))
    (hL : ∀ k ∈ K, ∀ Y : Mat, Y * k.val ∈ L ↔ Y ∈ L)
    (hℓ : ∀ v ∈ fixedVectors π₂ K, ℓ₂ v = ℓ₂' v) :
    (∫ Y in (L : Set Mat), (equalRankCornerCharacter F n ψ).complex (-Y) *
      pairFunctional ℓ₂ ℓ₁ (Ev A (lower r r F.Carrier Y)) ∂μ) =
    ∫ Y in (L : Set Mat), (equalRankCornerCharacter F n ψ).complex (-Y) *
      pairFunctional ℓ₂' ℓ₁ (Ev A (lower r r F.Carrier Y)) ∂μ := by
  let ψM := equalRankCornerCharacter F n ψ
  let b := equalRankTargetLowerJacquetVector F n π₁ π₂ s ψ ℓ₁ A
  let a (k : G) (Y : Mat) := Y * (k⁻¹).val
  let := (T).generalLinearTopologicalGroup (r + r)
  have hb : IsLocallyConstant b := by
    have hψ := isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex
    have hentry : Continuous (fun Y : Mat => Y (Fin.last n) 0) :=
      (continuous_apply 0).comp (continuous_apply (Fin.last n))
    have hcorner := hentry.comp continuous_neg
    have hA : IsLocallyConstant (Ev A) := Induction.eval_isLocallyConstant _ _ A
    exact (hψ.comp_continuous hcorner).comp₂
      ((hA.comp_continuous (continuous_lower r r F.Carrier)).comp (pairTensorContractRight ℓ₁))
      (· • ·)
  have hpres (k : G) (hk : k ∈ K) : MeasurePreserving (a k) μ μ := by
    refine ⟨(continuous_id.matrix_mul continuous_const).measurable, ?_⟩
    have hm := padicRectangularHaarScaling F T r r μ (1 : G) k
    rw [map_one, hdet k hk] at hm
    simp only [Units.val_one, one_pow, div_one, inv_one, one_smul] at hm
    simpa only [Units.val_one, Matrix.one_mul] using hm
  have hpre (k : G) (hk : k ∈ K) : a k ⁻¹' (L : Set Mat) = L :=
    Set.ext (hL k⁻¹ (K.inv_mem hk))
  have hcov (k : G) (hk : k ∈ K) (Y : Mat) : π₂ k (b Y) = b (a k Y) := by
    have hY : (Y * (k⁻¹).val) (Fin.last n) 0 = Y (Fin.last n) 0 := by
      conv_rhs => rw [← Matrix.mul_one Y]
      simp only [Matrix.mul_apply, hcol k⁻¹ (K.inv_mem hk)]
    dsimp only [b, a, equalRankTargetLowerJacquetVector]
    rw [map_smul, equalRankTargetLower_eval_covariant F n π₁ π₂ s ℓ₁ A k (hdet k hk)
      (hfix k⁻¹ (K.inv_mem hk)) Y, equalRankCornerCharacter_complex,
      equalRankCornerCharacter_complex, Matrix.neg_apply, Matrix.neg_apply, hY]
  have he := jacquetTruncation_eq_of_agreesOnFixedVectors μ hLc L.isOpen b hb π₂
    K a hpres hpre hcov ℓ₂ ℓ₂' hℓ
  simpa only [b, equalRankTargetLowerJacquetVector, map_smul, smul_eq_mul,
    pairFunctional_eq_contractRight] using he

end Langlands.Shahidi
