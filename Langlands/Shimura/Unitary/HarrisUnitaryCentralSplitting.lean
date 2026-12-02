import Langlands.Shimura.Unitary.HarrisUnitaryPair
import Mathlib.Analysis.Real.Sqrt

/-! # The split central scalar of the Harris similitude group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

universe v

variable (n : ℕ) (I : Type v) [DecidableEq I] (d : I)

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "Gℝ" => HarrisRealGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "ν" => AlgebraInvolution.multiplier σ

/-- Real scalar similitudes, `r ↦ (r · 1, r²)`. -/
def harrisSplitCentralScalar : ℝˣ →* Gℝ where
  toFun r := ⟨(AlgebraInvolution.scalarUnits r, r ^ 2), by
    rw [AlgebraInvolution.mem_similitudes_iff]
    change algebraMap ℝ M (r : ℝ) * σ (algebraMap ℝ M (r : ℝ)) =
      algebraMap ℝ M ((r : ℝ) ^ 2)
    rw [AlgebraInvolution.apply_algebraMap, pow_two, map_mul]⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (one_pow 2))
  map_mul' r s := Subtype.ext (Prod.ext (map_mul _ _ _) (mul_pow r s 2))

@[simp]
theorem harrisSplitCentralScalar_multiplier (r : ℝˣ) :
    ν (harrisSplitCentralScalar n I d r) = r ^ 2 :=
  rfl

/-- The real scalar similitudes are central. -/
theorem harrisSplitCentralScalar_commute (r : ℝˣ) (g : Gℝ) :
    Commute (harrisSplitCentralScalar n I d r) g := by
  apply Subtype.ext
  exact Prod.ext (AlgebraInvolution.scalarUnits_commute r g.val.1).eq (mul_comm _ _)

/-- The real scalar similitudes belong to the Harris stabilizer. -/
theorem harrisSplitCentralScalar_mem (r : ℝˣ) :
    harrisSplitCentralScalar n I d r ∈ K∞ := by
  rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer, Subgroup.mem_centralizer_iff]
  intro g _
  exact (harrisSplitCentralScalar_commute n I d r g).eq.symm

/-- An element of the Harris stabilizer has positive multiplier. -/
theorem harrisKInfinity_multiplier_pos (hn : 0 < n) (k : K∞) :
    0 < (ν k.val : ℝˣ).val := by
  let a := (k.val.val.1.val : M) d
  let J := signatureMatrix n (n - 1)
  let c : ℝ := (ν k.val : ℝˣ).val
  have hJ : J * J = 1 := signatureMatrix_sq n (n - 1)
  have hk := harrisKInfinity_commute n I d k.property
  change a * J = J * a at hk
  have h := congrFun (((σ).mem_similitudes_iff k.val.val).mp k.val.property) d
  change a * signatureAdjoint n (if d = d then n - 1 else n) a =
    algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c at h
  rw [ite_eq_left rfl] at h
  change a * (J * star a * J) = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c at h
  have h' : J * (a * star a) * J = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c := by
    calc
      J * (a * star a) * J = (J * a) * star a * J := by rw [mul_assoc J a]
      _ = (a * J) * star a * J := by rw [hk]
      _ = a * (J * star a * J) := by simp only [mul_assoc]
      _ = _ := h
  have he : a * star a = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c := by
    calc
      a * star a = (J * J) * (a * star a) * (J * J) := by rw [hJ, one_mul, mul_one]
      _ = J * (J * (a * star a) * J) * J := by simp only [mul_assoc]
      _ = J * algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c * J := by rw [h']
      _ = _ := by rw [← Algebra.commutes c J, mul_assoc, hJ, mul_one]
  let i : Fin n := ⟨0, hn⟩
  have hdiag := congrArg (fun b : Matrix (Fin n) (Fin n) ℂ => (b i i).re) he
  change ((a * star a) i i).re = (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c i i).re at hdiag
  simp only [Matrix.algebraMap_matrix_apply] at hdiag
  change ((a * star a) i i).re = c at hdiag
  have hnneg : 0 ≤ c := by
    rw [← hdiag, Matrix.mul_apply]
    change 0 ≤ Complex.reCLM (∑ j, a i j * star (a i j))
    rw [map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    let z : ℂ := a i j
    change 0 ≤ (z * (starRingEnd ℂ) z).re
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg ‖z‖
  exact lt_of_le_of_ne hnneg (Units.ne_zero (ν k.val)).symm

/-- The positive square root of the absolute real multiplier, as a scalar character. -/
def harrisAbsMultiplierRoot : Gℝ →* ℝˣ where
  toFun g := Units.mk0 √|(ν g : ℝˣ).val|
    (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Units.ne_zero (ν g))))
  map_one' := by
    apply Units.ext
    change √|(ν (1 : Gℝ) : ℝˣ).val| = (1 : ℝ)
    simp
  map_mul' g h := by
    apply Units.ext
    change √|(ν (g * h) : ℝˣ).val| = √|(ν g : ℝˣ).val| * √|(ν h : ℝˣ).val|
    rw [map_mul, Units.val_mul, abs_mul, Real.sqrt_mul (abs_nonneg _)]

/-- The square-root character recovers the multiplier on the Harris stabilizer. -/
theorem harrisAbsMultiplierRoot_sq (hn : 0 < n) (k : K∞) :
    harrisAbsMultiplierRoot n I d k.val ^ 2 = ν k.val := by
  apply Units.ext
  change (√|(ν k.val : ℝˣ).val|) ^ 2 = (ν k.val : ℝˣ).val
  rw [abs_of_pos (harrisKInfinity_multiplier_pos n I d hn k),
    Real.sq_sqrt (harrisKInfinity_multiplier_pos n I d hn k).le]

private def harrisKInfinityNormalized : K∞ →* Gℝ where
  toFun k := (harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d k.val))⁻¹ * k.val
  map_one' := by simp
  map_mul' k l := by
    let s (x : K∞) := harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d x.val)
    change (harrisSplitCentralScalar n I d
      (harrisAbsMultiplierRoot n I d (k.val * l.val)))⁻¹ * (k.val * l.val) =
      (s k)⁻¹ * k.val * ((s l)⁻¹ * l.val)
    rw [map_mul, map_mul, mul_inv_rev]
    have h := (harrisSplitCentralScalar_commute n I d
      (harrisAbsMultiplierRoot n I d l.val) k.val).inv_left
    change (s l)⁻¹ * (s k)⁻¹ * (k.val * l.val) = _
    have hc := (harrisSplitCentralScalar_commute n I d
      (harrisAbsMultiplierRoot n I d l.val) (s k)⁻¹).inv_left
    rw [hc.eq, mul_assoc (s k)⁻¹, mul_assoc (s k)⁻¹, ← mul_assoc (s l)⁻¹, h.eq]
    simp only [s, mul_assoc]

/-- Remove the positive scalar from a Harris stabilizer element to obtain an element of `K_c`. -/
def harrisKInfinityUnitaryProjection (hn : 0 < n) : K∞ →* Kc := by
  let f := (harrisKInfinityNormalized n I d).codRestrict (MonoidHom.ker ν) fun k => by
    change ν ((harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d k.val))⁻¹ * k.val) = 1
    rw [map_mul, map_inv, harrisSplitCentralScalar_multiplier, harrisAbsMultiplierRoot_sq n I d hn,
      inv_mul_cancel]
  let p := (σ).unitaryEquivKernel.symm.toMonoidHom.comp f
  refine p.codRestrict (Kc) fun k => ?_
  change (σ).unitaryInclusion (p k) ∈ K∞
  have h : (σ).unitaryInclusion (p k) = harrisKInfinityNormalized n I d k :=
    congrArg Subtype.val ((σ).unitaryEquivKernel.apply_symm_apply (f k))
  rw [h]
  exact (K∞).mul_mem ((K∞).inv_mem (harrisSplitCentralScalar_mem n I d _)) k.property

/-- The unitary projection includes as the normalization by the positive central scalar. -/
theorem harrisKInfinityUnitaryProjection_inclusion (hn : 0 < n) (k : K∞) :
    (σ).unitaryInclusion (harrisKInfinityUnitaryProjection n I d hn k).val =
      (harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d k.val))⁻¹ * k.val := by
  unfold harrisKInfinityUnitaryProjection
  exact congrArg Subtype.val ((σ).unitaryEquivKernel.apply_symm_apply _)

/-- The unitary projection restricts to the identity on the norm-one compact group. -/
@[simp]
theorem harrisKInfinityUnitaryProjection_compactInclusion (hn : 0 < n) (k : Kc) :
    harrisKInfinityUnitaryProjection n I d hn (harrisUnitaryCompactInclusion n I d k) = k := by
  have hroot : harrisAbsMultiplierRoot n I d ((σ).unitaryInclusion k.val) = 1 := by
    apply Units.ext
    change √|(1 : ℝ)| = 1
    simp
  have h := harrisKInfinityUnitaryProjection_inclusion n I d hn
    (harrisUnitaryCompactInclusion n I d k)
  change (σ).unitaryInclusion _ =
    (harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d ((σ).unitaryInclusion k.val)))⁻¹ *
      (σ).unitaryInclusion k.val at h
  rw [hroot, map_one, inv_one, one_mul] at h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun g : Gℝ => g.val.1) h

/-- The infinitesimal generator of the scalar subgroup, in the coordinates of the Harris pair. -/
def harrisSplitCentralLieGenerator (n : ℕ) (I : Type v) : HarrisLieAlgebra n I :=
  HarrisLieAlgebra.mk 2 1

/-- Removing the split central Lie component sends `(c,X)` to `X - (c/2) · 1`. -/
def harrisUnitaryLieProjection : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I where
  toFun X := HarrisUnitaryLieAlgebra.mk (X.matrices - (X.factor / 2) • (1 : M))
  map_add' X Y := by
    apply HarrisUnitaryLieAlgebra.ext
    change (X.matrices + Y.matrices) - ((X.factor + Y.factor) / 2) • (1 : M) =
      (X.matrices - (X.factor / 2) • (1 : M)) + (Y.matrices - (Y.factor / 2) • (1 : M))
    rw [add_div, add_smul]
    abel
  map_smul' c X := by
    apply HarrisUnitaryLieAlgebra.ext
    change c • X.matrices - ((c * X.factor) / 2) • (1 : M) =
      c • (X.matrices - (X.factor / 2) • (1 : M))
    rw [mul_div_assoc, mul_smul, smul_sub]
  map_lie' := by
    intro X Y
    apply HarrisUnitaryLieAlgebra.ext
    let a := X.matrices
    let b := Y.matrices
    change a * b - b * a - ((X.factor * Y.factor - Y.factor * X.factor) / 2) • (1 : M) =
      (a - (X.factor / 2) • (1 : M)) * (b - (Y.factor / 2) • (1 : M)) -
        (b - (Y.factor / 2) • (1 : M)) * (a - (X.factor / 2) • (1 : M))
    rw [mul_comm X.factor Y.factor, sub_self, zero_div, zero_smul, sub_zero]
    simp only [← Algebra.algebraMap_eq_smul_one]
    let α := algebraMap ℂ M (X.factor / 2)
    let β := algebraMap ℂ M (Y.factor / 2)
    change a * b - b * a = (a - α) * (b - β) - (b - β) * (a - α)
    have h₁ : α * b = b * α := Algebra.commutes _ _
    have h₂ : β * a = a * β := Algebra.commutes _ _
    have h₃ : α * β = β * α := Algebra.commutes _ _
    simp only [sub_mul, mul_sub, h₁, h₂, h₃]
    abel

omit [DecidableEq I] in
/-- The Lie projection is a retraction of the norm-one Lie inclusion. -/
@[simp] theorem harrisUnitaryLieProjection_inclusion (Y : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryLieProjection n I (harrisUnitaryLieInclusion n I Y) = Y := by
  apply HarrisUnitaryLieAlgebra.ext
  change Y.matrices - ((0 : ℂ) / 2) • (1 : M) = Y.matrices
  simp

end Langlands.Shimura
