import Langlands.Geometry.Manifold.LinearLieGroup.InvariantDifferentiation
import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure

/-! # The trace Casimir as a real differential operator -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.LinearLieGroup Langlands.Shimura
open scoped ContDiff

namespace Langlands.RealReductive.UnitaryCasimir

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : ι → ℕ)

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
attribute [local instance] productMatrices_completeSpace

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "L" => unitaryLie ι n p
local notation "σ" => productUnitaryInvolution ι n p

/-- The diagonal signs of the signature form. -/
def signatureSign (r : ℕ) (a : Fin n) : ℝ := if a.val < r then 1 else -1

@[simp] theorem signatureSign_mul_self (r : ℕ) (a : Fin n) :
    signatureSign r a * signatureSign r a = 1 := by
  unfold signatureSign
  split <;> simp

/-- The matrix unit at one factor and one pair of indices. -/
def factorUnit (j : ι × Fin n × Fin n) : A :=
  Pi.single j.1 (Matrix.single j.2.1 j.2.2 1)

omit [Fintype ι] in
/-- The signature adjoint takes a matrix unit to a signed transposed matrix unit. -/
theorem adjoint_factorUnit (i : ι) (a b : Fin n) :
    σ (factorUnit (i, a, b)) = (signatureSign (p i) a * signatureSign (p i) b) •
      factorUnit (i, b, a) := by
  ext j s t
  change signatureAdjoint n (p j) (factorUnit (i, a, b) j) s t = _
  by_cases hj : j = i
  · subst j
    by_cases hs : s = b <;> by_cases ht : t = a <;>
      simp [factorUnit, ComplexMatrix.signatureAdjoint_entry, Matrix.single, signatureSign,
        hs, ht, Ne.symm, mul_comm]
  · simp [factorUnit, hj, Pi.smul_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- The signature adjoint is antilinear for multiplication by `I`. -/
theorem adjoint_I_smul (M : A) : σ (Complex.I • M) = -(Complex.I • σ M) := by
  ext i a b
  change signatureAdjoint n (p i) (Complex.I • M i) a b =
    -(Complex.I * signatureAdjoint n (p i) (M i) a b)
  simp only [ComplexMatrix.signatureAdjoint_entry, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_I]
  ring

omit [Fintype ι] in
/-- Real tangent directions obtained from a matrix unit and its signature adjoint. -/
def direction (j : ι × Fin n × Fin n) : Bool → L
  | false => ⟨factorUnit j - σ (factorUnit j), by
      rw [mem_unitaryLie_iff]
      rw [map_sub]
      change σ (factorUnit j) - σ (σ (factorUnit j)) = _
      rw [AlgebraInvolution.apply_apply, neg_sub]⟩
  | true => ⟨Complex.I • (factorUnit j + σ (factorUnit j)), by
      rw [mem_unitaryLie_iff, adjoint_I_smul]
      congr 2
      rw [map_add, AlgebraInvolution.apply_apply, add_comm]⟩

omit [Fintype ι] in
/-- The coefficients from the signature in the trace Casimir. -/
def squareWeight (j : ι × Fin n × Fin n) : ℝ :=
  -(signatureSign (p j.1) j.2.1 * signatureSign (p j.1) j.2.2) / 4

/-- The real sum of invariant differential squares on ambient functions. -/
def operator (F : A → ℂ) (M : A) : ℂ :=
  ∑ j : (ι × Fin n × Fin n) × Bool,
    squareWeight p j.1 • leftInvariantDeriv (direction p j.1 j.2 : A)
      (leftInvariantDeriv (direction p j.1 j.2 : A) F) M

omit [Fintype ι] [DecidableEq ι] in
private theorem pair_of_squares {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : A →ₗ[ℂ] A →ₗ[ℂ] E) (e f : A) :
    B (e - f) (e - f) + B (Complex.I • (e + f)) (Complex.I • (e + f)) =
      (-2 : ℂ) • (B e f + B f e) := by
  have hI : B (Complex.I • (e + f)) (Complex.I • (e + f)) = -B (e + f) (e + f) := by
    simp only [map_smul, LinearMap.smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hI]
  simp only [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply]
  module

omit [Fintype ι] in
private theorem weighted_pair {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : A →ₗ[ℂ] A →ₗ[ℂ] E) (i : ι) (a b : Fin n) :
    let e := factorUnit (i, a, b)
    let f := factorUnit (i, b, a)
    (squareWeight p (i, a, b) : ℂ) • B (direction p (i, a, b) false : A)
        (direction p (i, a, b) false : A) +
      (squareWeight p (i, a, b) : ℂ) • B (direction p (i, a, b) true : A)
        (direction p (i, a, b) true : A) = (2 : ℂ)⁻¹ • (B e f + B f e) := by
  dsimp only
  have h : signatureSign (p i) a * signatureSign (p i) b = 1 ∨
      signatureSign (p i) a * signatureSign (p i) b = -1 := by
    unfold signatureSign
    split <;> split <;> norm_num
  rw [← smul_add]
  simp only [direction, adjoint_factorUnit, squareWeight]
  rcases h with h | h
  · simp only [h, one_smul, pair_of_squares, smul_smul]
    norm_num
  · simp only [h, neg_smul, one_smul, pair_of_squares, map_neg, LinearMap.neg_apply]
    module

/-- Contracting a complex bilinear map against the real squares gives its matrix-unit trace. -/
theorem sum_weighted_pair {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : A →ₗ[ℂ] A →ₗ[ℂ] E) :
    ∑ j : (ι × Fin n × Fin n) × Bool, (squareWeight p j.1 : ℂ) •
        B (direction p j.1 j.2 : A) (direction p j.1 j.2 : A) =
      ∑ j : ι × Fin n × Fin n, B (factorUnit j) (factorUnit (j.1, j.2.2, j.2.1)) := by
  classical
  let swap : (ι × Fin n × Fin n) ≃ (ι × Fin n × Fin n) :=
    Equiv.prodCongr (Equiv.refl ι) (Equiv.prodComm _ _)
  let t (j : ι × Fin n × Fin n) := B (factorUnit j) (factorUnit (swap j))
  have hswap : ∑ j, t (swap j) = ∑ j, t j :=
    Fintype.sum_equiv swap _ _ (fun _ => rfl)
  calc
    _ = ∑ j, (2 : ℂ)⁻¹ • (t j + t (swap j)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      rintro ⟨i, a, b⟩ _
      rw [Fintype.sum_bool, add_comm]
      exact weighted_pair p B i a b
    _ = _ := by
      rw [← Finset.smul_sum, Finset.sum_add_distrib, hswap, ← two_smul ℂ, smul_smul]
      norm_num
      refine Finset.sum_congr rfl ?_
      rintro ⟨i, a, b⟩ _
      rfl

local notation "derivExp" => isExpLieAlgebra_unitaryLie ι n p
local notation "val" => unitaryMatrices ι n p

omit [DecidableEq ι] in
/-- Real smoothness transports through the function giving the entries of all factors. -/
def coordinates : A ≃L[ℝ] (ι → Fin n → Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M i a b => M i a b
      invFun := fun f i => Matrix.of (f i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem contDiff_operator {F : A → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (operator p F) := by
  unfold operator
  apply ContDiff.sum
  intro j hj
  exact (contDiff_leftInvariantDeriv _ (contDiff_leftInvariantDeriv _ hF)).const_smul _

omit [DecidableEq ι] in
private theorem compactSupport_derivative (X : L) {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hK : HasCompactSupport (F ∘ val)) :
    HasCompactSupport (leftInvariantDeriv (X : A) F ∘ val) :=
  hK.of_isClosed_subset isClosed_closure
    ((derivExp).tsupport_leftInvariantDeriv_subset X (hF.differentiable (by simp)))

theorem compactSupport_operator {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hK : HasCompactSupport (F ∘ val)) : HasCompactSupport (operator p F ∘ val) := by
  have heq : operator p F ∘ val =
      ∑ j : (ι × Fin n × Fin n) × Bool, squareWeight p j.1 •
        (leftInvariantDeriv (direction p j.1 j.2 : A)
          (leftInvariantDeriv (direction p j.1 j.2 : A) F) ∘ val) := by
    funext g
    simp [operator, Finset.sum_apply]
  rw [heq]
  apply HasCompactSupport.finset_sum
  intro j _
  exact (compactSupport_derivative p _ (contDiff_leftInvariantDeriv _ hF)
    (compactSupport_derivative p _ hF hK)).smul_left

omit [DecidableEq ι] in
private theorem integral_square_mul (μ : Measure G) [μ.IsHaarMeasure] (X : L) {F H : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport (F ∘ val)) :
    (∫ g, leftInvariantDeriv (X : A) (leftInvariantDeriv (X : A) F) (val g) * H (val g) ∂μ) =
      ∫ g, F (val g) * leftInvariantDeriv (X : A) (leftInvariantDeriv (X : A) H) (val g) ∂μ := by
  let := isMulRightInvariant_of_isHaarMeasure ι n p μ
  calc
    _ = -(∫ g, leftInvariantDeriv (X : A) F (val g) * leftInvariantDeriv (X : A) H (val g) ∂μ) :=
      (derivExp).integral_leftInvariantDeriv_mul μ X (contDiff_leftInvariantDeriv _ hF) hH
        (compactSupport_derivative p X hF hK)
    _ = _ := by
      have h := (derivExp).integral_leftInvariantDeriv_mul μ X hF
        (contDiff_leftInvariantDeriv (X : A) hH) hK
      simpa only [neg_neg, unitaryMatrices] using congrArg Neg.neg h

/-- The real Casimir is symmetric for the bilinear Haar pairing. -/
theorem integral_operator_mul (μ : Measure G) [μ.IsHaarMeasure] {F H : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport (F ∘ val)) :
    (∫ g, operator p F (val g) * H (val g) ∂μ) = ∫ g, F (val g) * operator p H (val g) ∂μ := by
  classical
  let δ (j : (ι × Fin n × Fin n) × Bool) (U : A → ℂ) :=
    leftInvariantDeriv (direction p j.1 j.2 : A) (leftInvariantDeriv (direction p j.1 j.2 : A) U)
  have hδ j {U : A → ℂ} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (δ j U) :=
    contDiff_leftInvariantDeriv _ (contDiff_leftInvariantDeriv _ hU)
  have hδK j : HasCompactSupport (δ j F ∘ val) :=
    compactSupport_derivative p _ (contDiff_leftInvariantDeriv _ hF)
      (compactSupport_derivative p _ hF hK)
  have hv : Continuous val := continuous_val_val _
  change (∫ g, (∑ j, squareWeight p j.1 • δ j F (val g)) * H (val g) ∂μ) =
    ∫ g, F (val g) * (∑ j, squareWeight p j.1 • δ j H (val g)) ∂μ
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul, integral_smul, integral_square_mul p μ _ hF hH hK]
  · intro j _
    exact (((hF.continuous.comp hv).mul ((hδ j hH).continuous.comp hv)).integrable_of_hasCompactSupport
      (μ := μ) hK.mul_right).smul (squareWeight p j.1)
  · intro j _
    exact ((((hδ j hF).continuous.comp hv).mul (hH.continuous.comp hv)).integrable_of_hasCompactSupport
      (μ := μ) (hδK j).mul_right).smul (squareWeight p j.1)

end Langlands.RealReductive.UnitaryCasimir
