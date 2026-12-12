import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule

/-! # The diagonal Lie weights of the finite real translation module -/

set_option autoImplicit false

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.RealReductive HarishChandraPair
open scoped TensorProduct Matrix.Norms.Operator
open private complexScalarMatrix matrixConjugation from
  Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
open private translationDiagonalUnit from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationTensor
open private coordinateAction coordinateAction_apply translationFrechet translationHarishChandraEquiv from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)

local notation "R" => glReal n
local notation "B" => blockPairedBasisUnit σ hσ
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "MatR" => Matrix (Fin n) (Fin n) ℝ
local notation "MatC" => Matrix (Fin n) (Fin n) ℂ

private def pairedTranslationAlgebraHom : MatR →ₐ[ℝ] MatC :=
  ((matrixConjugation B⁻¹).restrictScalars ℝ).toAlgHom.comp
    { complexScalarMatrix with
      commutes' t := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        ext i j
        by_cases hij : i = j <;> simp [complexScalarMatrix, hij] }

private theorem pairedTranslationAlgebraHom_apply (X : MatR) :
    pairedTranslationAlgebraHom σ hσ X = (↑B⁻¹ : MatC) * X.map Complex.ofReal * (B : MatC) := by
  change (↑B⁻¹ : MatC) * X.map Complex.ofReal * (↑((B⁻¹)⁻¹) : MatC) = _
  rw [inv_inv]

private theorem pairedTranslationAlgebraHom_lie (X : (R).lieAlgebra) :
    pairedTranslationAlgebraHom σ hσ (X : MatR) = E ((1 : ℂ) ⊗ₜ[ℝ] X) := by
  rw [pairedTranslationAlgebraHom_apply, glRealPairedLieMatrix_tmul, one_smul]

private theorem realTranslationMatrix_exp_diagonal (X : (R).lieAlgebra) (z : Fin n → ℂ)
    (hX : E ((1 : ℂ) ⊗ₜ[ℝ] X) = Matrix.diagonal z) (t : ℝ) :
    realTranslationMatrix σ hσ ((R).exp (t • X)) = translationDiagonalFlow z t := by
  let normR := moduleNormedRing MatR
  let : NormedRing MatR := normR
  let : SeminormedRing MatR := normR.toSeminormedRing
  let : @NormedAlgebra ℝ MatR _ normR.toSeminormedRing := moduleNormedAlgebra MatR
  let normQ : @NormedAlgebra ℚ MatR _ normR.toSeminormedRing := NormedAlgebra.restrictScalars ℚ ℝ MatR
  let : NormedAlgebra ℚ MatC := NormedAlgebra.restrictScalars ℚ ℂ MatC
  let completeR := moduleNormedRing_completeSpace MatR
  let A := pairedTranslationAlgebraHom σ hσ
  apply Units.ext
  change (glRealPairedMatrixUnit σ hσ ((R).exp (t • X)) : MatC) = _
  rw [glRealPairedMatrixUnit_val, ← pairedTranslationAlgebraHom_apply]
  change A (↑((R).toUnits ((R).exp (t • X))) : MatR) = _
  rw [RealReductiveGroup.coe_toUnits_exp]
  change A (NormedSpace.exp (t • (X : MatR))) = _
  have hA : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have hExp : A (NormedSpace.exp (t • (X : MatR))) = NormedSpace.exp (A (t • (X : MatR))) :=
    @NormedSpace.map_exp MatR MatC normR normQ completeR inferInstance inferInstance
      _ _ _ A hA (t • (X : MatR))
  rw [hExp, map_smul]
  change NormedSpace.exp (t • pairedTranslationAlgebraHom σ hσ (X : MatR)) = _
  rw [pairedTranslationAlgebraHom_lie, hX]
  rw [← Matrix.diagonal_smul]
  rw [Matrix.exp_diagonal]
  change Matrix.diagonal (NormedSpace.exp (t • z)) =
    Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * z i))
  congr 1
  funext i
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rfl

/-- Evaluating the signed occurrence weight on a diagonal Lie element. -/
def translationWeightForm {p m : ℕ} (v : TranslationTensorIndex n p m) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun z := ∑ i, (exteriorTranslationWeight (fun j => (v j).1) (fun j => (v j).2) i : ℂ) * z i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The diagonal Lie algebra in the paired basis. -/
def translationDiagonalLie : (Fin n → ℂ) →ₗ[ℂ] (R).complexLieAlgebra :=
  (E).symm.toLinearEquiv.toLinearMap.comp (Matrix.diagonalLinearMap (Fin n) ℂ ℂ)

private theorem translationLieAction_of_real_direction {p m : ℕ} (X : (R).lieAlgebra) (z : Fin n → ℂ)
    (hX : E ((1 : ℂ) ⊗ₜ[ℝ] X) = Matrix.diagonal z) (v : TranslationTensorIndex n p m) :
    (realTranslationTensorPair n p m σ hσ).lieAction ((1 : ℂ) ⊗ₜ[ℝ] X)
        (translationCoordinates n p m (translationTensorBasis n p m v)) =
      translationWeightForm v z • translationCoordinates n p m (translationTensorBasis n p m v) := by
  let π := translationFrechet p m σ hσ
  let b := translationTensorBasis n p m v
  let x := translationCoordinates n p m b
  let w := translationWeightForm v z
  have hflow (t : ℝ) : π.action ((R).exp (t • X)) x = Complex.exp ((t : ℂ) * w) • x := by
    change coordinateAction p m σ hσ ((R).exp (t • X))
      (translationCoordinates n p m b) = _
    rw [coordinateAction_apply, realTranslationMatrix_exp_diagonal σ hσ X z hX,
      realSegmentTranslationTensor n p m v z t, map_smul]
    rfl
  have hs : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w)) w 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
      ((hasDerivAt_mul_const (x := (0 : ℂ)) w).cexp.comp_ofReal (z := (0 : ℝ)))
  have hd : HasLieDerivativeFrechet R π X x (w • x) := by
    unfold HasLieDerivativeFrechet
    simp only [hflow]
    simpa only [zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] using
      (hs.smul_const x).tendsto_slope_zero
  let e := translationHarishChandraEquiv p m σ hσ
  change e (harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] X) (e.symm x)) = w • x
  rw [harishChandraLieAction_tmul, one_smul]
  exact hd.lieDerivativeFrechet_eq

private theorem translationLieAction_of_real_diagonal {p m : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, star (z (σ i)) = z i) (v : TranslationTensorIndex n p m) :
    (realTranslationTensorPair n p m σ hσ).lieAction (translationDiagonalLie σ hσ z)
        (translationCoordinates n p m (translationTensorBasis n p m v)) =
      translationWeightForm v z • translationCoordinates n p m (translationTensorBasis n p m v) := by
  have hReal : IsRealUnderBlockReversal σ (Matrix.diagonal z) := by
    intro i j
    by_cases h : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using hz i
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (σ.injective.ne h)]
  obtain ⟨Y, hY⟩ := (blockPairedRealCoordinates (Fin n) σ hσ _).mp hReal
  let X : (R).lieAlgebra := ⟨Y, by rw [(generalLinearStructure n).1.2.2.2]; exact LieSubalgebra.mem_top Y⟩
  have hX : E ((1 : ℂ) ⊗ₜ[ℝ] X) = Matrix.diagonal z := by
    rw [glRealPairedLieMatrix_tmul, one_smul]
    exact hY
  have he : translationDiagonalLie σ hσ z = (1 : ℂ) ⊗ₜ[ℝ] X := (E).injective (by
    change E ((E).symm (Matrix.diagonal z)) = _
    rw [LieEquiv.apply_symm_apply]
    exact hX.symm)
  rw [he]
  exact translationLieAction_of_real_direction σ hσ X z hX v

/-- The complex diagonal Lie algebra acts by the signed subset occurrences
on the coordinate basis of the real translation module. -/
def RealSegmentTranslationDiagonalStatement : Prop :=
  ∀ (n p m : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
    (z : Fin n → ℂ) (v : TranslationTensorIndex n p m),
    (realTranslationTensorPair n p m σ hσ).lieAction (translationDiagonalLie σ hσ z)
        (translationCoordinates n p m (translationTensorBasis n p m v)) =
      translationWeightForm v z • translationCoordinates n p m (translationTensorBasis n p m v)

theorem realSegmentTranslationDiagonal : RealSegmentTranslationDiagonalStatement := by
  intro n p m σ hσ z v
  let zc : Fin n → ℂ := fun i => star (z (σ i))
  let x : Fin n → ℂ := fun i => (z i + zc i) / 2
  let y : Fin n → ℂ := fun i => -Complex.I * ((z i - zc i) / 2)
  have hx (i : Fin n) : star (x (σ i)) = x i := by
    simp [x, zc, hσ i, add_comm]
  have hy (i : Fin n) : star (y (σ i)) = y i := by
    simp only [y, zc, star_mul, star_neg, Complex.star_def, map_div₀, map_sub, map_ofNat,
      Complex.conj_conj, hσ i, Complex.conj_I, neg_neg]
    ring
  have hz : z = x + Complex.I • y := by
    ext i
    change z i = (z i + zc i) / 2 + Complex.I * (-Complex.I * ((z i - zc i) / 2))
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    ring
  rw [hz]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    translationLieAction_of_real_diagonal σ hσ x hx v, translationLieAction_of_real_diagonal σ hσ y hy v,
    add_smul, smul_smul, smul_eq_mul]

#check RealSegmentTranslationDiagonalStatement

end Langlands.NormalizedIntertwining.Archimedean
