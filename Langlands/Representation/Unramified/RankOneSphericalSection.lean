import Langlands.Representation.Unramified.PrincipalSeriesHecke
import Langlands.Representation.Unramified.RankOneSphericalIntegral
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # The unramified principal series along the lower root of `GL₂` -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix NNReal

set_option autoImplicit false

universe u

namespace Langlands.Unramified

open Langlands.GeneralLinear Langlands.GeneralLinear.BlockShape LocalFactor.PadicAbelian
  Correspondence SphericalExistence

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation "D" => F.canonicalTopologicalData
local notation "L" => F.Carrier
local notation "V" => PiTensorProduct ℂ (fun _ : Fin (borelShape 1).length => ℂ)
local notation "K" => sphericalSubgroup F 1
local notation "B" => borelShape 1

private local instance : TopologicalSpace L := (D).topology
local instance : ValuativeRel L := (D).valuativeRel
local instance : IsNonarchimedeanLocalField L := (D).localField
private local instance (n : ℕ) : TopologicalSpace (GeneralLinear n L) := F.canonicalGeneralLinearTopology n
private local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n L) := F.canonicalGeneralLinearTopologicalGroup n
local instance : MeasurableSpace L := borel L

/-- The point with lower root coordinate `x` in `GL₂`. -/
def lowerRootPoint (x : L) : GeneralLinear 2 L :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; x, 1]
    (by simp [Matrix.det_fin_two_of])

private theorem lowerRootPoint_mem_spherical {x : L} (hx : x ∈ (D).Integers) :
    lowerRootPoint F x ∈ K := by
  let x₀ : (D).Integers := ⟨x, hx⟩
  let A : Matrix (Fin 2) (Fin 2) (D).Integers := !![1, 0; x₀, 1]
  refine ⟨Matrix.GeneralLinearGroup.mk'' A (by simp [A, Matrix.det_fin_two_of]), ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private def upperRootFactor (x : L) (hx : x ≠ 0) : GeneralLinear 2 L :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![x⁻¹, 1; 0, x]
    (by simp [Matrix.det_fin_two_of, hx])

private def integralRootFactor (x : L) : GeneralLinear 2 L :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, x⁻¹]
    (by simp [Matrix.det_fin_two_of])

private theorem lowerRootPoint_factor (x : L) (hx : x ≠ 0) :
    lowerRootPoint F x = upperRootFactor F x hx * integralRootFactor F x := by
  apply Units.ext
  change !![(1 : L), 0; x, 1] = !![x⁻¹, 1; 0, x] * !![0, -1; 1, x⁻¹]
  rw [Matrix.mul_fin_two]
  simp [hx]

private theorem integralRootFactor_mem_spherical (x : L) (hx : x⁻¹ ∈ (D).Integers) :
    integralRootFactor F x ∈ K := by
  let x₀ : (D).Integers := ⟨x⁻¹, hx⟩
  let A : Matrix (Fin 2) (Fin 2) (D).Integers := !![0, -1; 1, x₀]
  refine ⟨Matrix.GeneralLinearGroup.mk'' A (by simp [A, Matrix.det_fin_two_of]), ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem upperRootFactor_mem_parabolic (x : L) (hx : x ≠ 0) :
    upperRootFactor F x hx ∈ (B).parabolic L := by
  apply mem_parabolic_of_isUpperTriangular
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (simp at hij; done) | rfl

private def rankOneDiagonal (x : L) (hx : x ≠ 0) : Fin 2 → Lˣ :=
  ![(Units.mk0 x hx)⁻¹, Units.mk0 x hx]

/-- The diagonal Levi element `diag(x⁻¹, x)` of the Borel subgroup of `GL₂`. -/
private abbrev rankOneLevi (x : L) (hx : x ≠ 0) : (B).Levi L :=
  singletonLevi L (rankOneDiagonal F x hx)

private theorem leviProjection_upperRootFactor (x : L) (hx : x ≠ 0) :
    (B).leviProjection L ⟨upperRootFactor F x hx, upperRootFactor_mem_parabolic F x hx⟩ =
      rankOneLevi F x hx := by
  change (singletons 2).leviProjection L ⟨upperRootFactor F x hx, _⟩ =
    singletonLevi L (rankOneDiagonal F x hx)
  funext j
  apply Units.ext
  ext a b
  obtain rfl : a = b := Subsingleton.elim a b
  rw [leviProjection_apply, singletons_index, singletonLevi_apply]
  fin_cases j
  · change x⁻¹ = _
    simp [rankOneDiagonal, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  · change x = _
    simp [rankOneDiagonal, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

private theorem blockTensor_rankOneLevi (z : Fin 2 → ℂˣ) (x : L) (hx : x ≠ 0) (w : V) :
    (B).blockTensor (blockCharacters F z) (rankOneLevi F x hx) w =
      ((∏ j, character F (z j) (rankOneDiagonal F x hx j) : ℂˣ) : ℂ) • w := by
  have h : ((B).blockTensor (blockCharacters F z) (rankOneLevi F x hx) : Module.End ℂ V) =
      ((∏ j, character F (z j) (rankOneDiagonal F x hx j) : ℂˣ) : ℂ) • LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    erw [LinearMap.compMultilinearMap_apply, blockTensor_tprod]
    have hσ (j : Fin (B).length) :
        blockCharacters F z j (rankOneLevi F x hx j) (v j) =
          (character F (z j) (rankOneDiagonal F x hx j) : ℂ) • v j :=
      characterRepresentation_scalar F (characterTuple F z j) _ (v j)
    simp_rw [hσ]
    rw [MultilinearMap.map_smul_univ, LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Units.coe_prod]
    rfl
  rw [h]
  rfl

private theorem sqrtModulus_rankOneLevi (x : L) (hx : x ≠ 0) :
    ((NNReal.sqrt ((D).leviModulus B (rankOneLevi F x hx) : ℝ≥0)) : ℝ) =
      ((D).normalizedAbs x)⁻¹ := by
  have hmod : (D).leviModulus B (rankOneLevi F x hx) = _ :=
    (D).leviModulus_singletonLevi (rankOneDiagonal F x hx)
  have h01 : (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j)) = {1} := by decide
  have h10 : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j)) = ∅ := by decide
  rw [hmod, Fin.prod_univ_two, h01, h10]
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, Units.val_div_eq_div_val,
    Real.coe_sqrt, NNReal.coe_div, (D).normalizedAbsUnits_coe]
  change Real.sqrt ((D).normalizedAbs x⁻¹ / (D).normalizedAbs x) = _
  have hInv : (D).normalizedAbs x⁻¹ = ((D).normalizedAbs x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← (D).normalizedAbs_mul, inv_mul_cancel₀ hx, (D).normalizedAbs_one]
  rw [hInv, div_eq_mul_inv, ← pow_two, Real.sqrt_sq (inv_nonneg.mpr ((D).normalizedAbs_nonneg x))]

private theorem character_rankOneDiagonal (z : Fin 2 → ℂˣ) (x : L) (hx : x ≠ 0)
    (hord : (D).ord x < 0) :
    (∏ j, character F (z j) (rankOneDiagonal F x hx j) : ℂˣ) =
      (z 0 / z 1) ^ (-(D).ord x).toNat := by
  rw [Fin.prod_univ_two, character_apply, character_apply]
  change z 0 ^ (D).ord x⁻¹ * z 1 ^ (D).ord x = _
  rw [(D).ord_inv]
  let m := (-(D).ord x).toNat
  have hm : (m : ℤ) = -(D).ord x := Int.toNat_of_nonneg (by omega)
  have hn : (D).ord x = -(m : ℤ) := by omega
  change _ = (z 0 / z 1) ^ m
  rw [← hm, hn, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_pow, inv_pow]

/-- The restriction of a spherical principal-series vector to the lower root
is its value at the identity multiplied by the rank-one shell kernel. -/
theorem eval_lowerRootPoint (z : Fin 2 → ℂˣ)
    (φ : fixedVectors (principalSeriesOfTuple F z) K) (x : L) :
    Induction.eval _ _ (φ : Induction.SmoothFunctions ((B).parabolic L) (borelInducing F z))
        (lowerRootPoint F x) =
      rankOneSphericalKernel D ((z 0 / z 1 : ℂˣ) : ℂ) x •
        Induction.eval _ _ (φ : Induction.SmoothFunctions ((B).parabolic L) (borelInducing F z)) 1 := by
  classical
  let ψ : Induction.SmoothFunctions ((B).parabolic L) (borelInducing F z) := φ
  let ev (g : GeneralLinear 2 L) := Induction.eval _ _ ψ g
  have hRight (g k : GeneralLinear 2 L) (hk : k ∈ K) : ev (g * k) = ev g := by
    have hfix : principalSeriesOfTuple F z k ψ = ψ := φ.property ⟨k, hk⟩
    change Induction.eval _ _ ψ (g * k) = Induction.eval _ _ ψ g
    rw [← eval_principalSeriesOfTuple F z k g ψ, hfix]
  change ev (lowerRootPoint F x) =
    rankOneSphericalKernel D ((z 0 / z 1 : ℂˣ) : ℂ) x • ev 1
  by_cases hx : x ∈ integerRing D
  · have hxI : x ∈ (D).Integers := by rwa [integerRing_eq] at hx
    rw [← one_mul (lowerRootPoint F x), hRight _ _ (lowerRootPoint_mem_spherical F hxI)]
    simp [rankOneSphericalKernel, hx]
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact hx ⟨0, rfl⟩
  have hord : (D).ord x < 0 :=
    lt_of_not_ge (fun h => hx ((mem_integerRing_iff_nonneg_order D hx₀).mpr h))
  have hxInv : x⁻¹ ∈ (D).Integers := by
    have h : x⁻¹ ∈ integerRing D := by
      rw [mem_integerRing_iff_nonneg_order D (inv_ne_zero hx₀), (D).ord_inv]
      omega
    rwa [integerRing_eq] at h
  rw [lowerRootPoint_factor F x hx₀, hRight _ _ (integralRootFactor_mem_spherical F x hxInv)]
  have hcov := (D).normalizedProductInduced_covariant B (blockCharacters F z) ψ
    ⟨upperRootFactor F x hx₀, upperRootFactor_mem_parabolic F x hx₀⟩ 1
  rw [mul_one, leviProjection_upperRootFactor, blockTensor_rankOneLevi, smul_smul] at hcov
  change ev (upperRootFactor F x hx₀) = _ at hcov
  rw [hcov, sqrtModulus_rankOneLevi, character_rankOneDiagonal F z x hx₀ hord]
  simp only [rankOneSphericalKernel, hx, ↓reduceIte, Complex.ofReal_inv, Units.val_pow_eq_pow_val]
  rfl

/-- Integrating any scalar evaluation of the spherical vector along the lower
root multiplies its identity value by the rank-one rational factor times the
volume of the integer ring. -/
theorem integral_eval_lowerRootPoint (z : Fin 2 → ℂˣ)
    (φ : fixedVectors (principalSeriesOfTuple F z) K) (ℓ : V →ₗ[ℂ] ℂ)
    (μ : HarmonicAnalysis.AdditiveHaarMeasure L)
    (hz : ‖((z 0 / z 1 : ℂˣ) : ℂ)‖ < 1) :
    let ev (g : GeneralLinear 2 L) := Induction.eval _ _
      (φ : Induction.SmoothFunctions ((B).parabolic L) (borelInducing F z)) g
    Integrable (fun x => ℓ (ev (lowerRootPoint F x))) μ.measure ∧
      (∫ x, ℓ (ev (lowerRootPoint F x)) ∂μ.measure) =
        ((μ.measure (integerRing D)).toReal : ℂ) *
          ((1 - ((D).residueCardinality : ℂ)⁻¹ * ((z 0 / z 1 : ℂˣ) : ℂ)) /
            (1 - ((z 0 / z 1 : ℂˣ) : ℂ))) * ℓ (ev 1) := by
  intro ev
  have h := integral_rankOneSphericalKernel D μ (D).uniformizerUnit (D).ord_uniformizer hz
  have he : (fun x => ℓ (ev (lowerRootPoint F x))) =
      fun x => rankOneSphericalKernel D ((z 0 / z 1 : ℂˣ) : ℂ) x * ℓ (ev 1) := by
    funext x
    simpa only [ev, map_smul, smul_eq_mul] using congrArg ℓ (eval_lowerRootPoint F z φ x)
  rw [he, integral_mul_const, h.2]
  exact ⟨h.1.mul_const _, rfl⟩

end Langlands.Unramified
