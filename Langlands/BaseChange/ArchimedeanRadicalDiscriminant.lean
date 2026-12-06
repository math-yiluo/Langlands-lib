import Langlands.BaseChange.ArchimedeanRadicalDisplacement
import Langlands.BaseChange.RadicalConjugationPushforward
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.Representation.Plancherel.TorusNormKernel.FieldNormCompact
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-! # The real determinant of the radical displacement -/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.BaseChange.RadicalDistance
open Langlands.BaseChange.TwistedLocalDescent

universe u

section Coordinates

variable {F : Type u} [Field F] {n : ℕ} (B : BlockShape n)

local notation "U" => B.unipotentRadical F
local notation "V" => B.RadicalCoordinates F
local notation "Mat" => Matrix (Fin n) (Fin n) F

private def upperEntry (ij : B.UpperPair)
    (a : Fin (B.size ij.1.1)) (b : Fin (B.size ij.1.2)) : UpperBlockPosition B :=
  ⟨(B.index ij.1.1 a, B.index ij.1.2 b), by
    change (B.indexEquiv.symm (B.indexEquiv ⟨ij.1.1, a⟩)).1 <
      (B.indexEquiv.symm (B.indexEquiv ⟨ij.1.2, b⟩)).1
    simpa only [Equiv.symm_apply_apply] using ij.2⟩

private def upperEntryCoordinates : V ≃ₗ[F] (UpperBlockPosition B → F) where
  toFun X p :=
    X ⟨(B.coordinateBlock p.1.1, B.coordinateBlock p.1.2), p.2⟩
      (B.indexEquiv.symm p.1.1).2 (B.indexEquiv.symm p.1.2).2
  invFun x ij a b := x (upperEntry B ij a b)
  left_inv X := by
    funext ij a b
    rcases ij with ⟨⟨i, j⟩, hij⟩
    have h (s t : Σ k : Fin B.length, Fin (B.size k))
        (hs : s = ⟨i, a⟩) (ht : t = ⟨j, b⟩) (hst : s.1 < t.1) :
        X ⟨(s.1, t.1), hst⟩ s.2 t.2 = X ⟨(i, j), hij⟩ a b := by
      subst s t
      rfl
    exact h _ _ (B.indexEquiv.symm_apply_apply ⟨i, a⟩)
      (B.indexEquiv.symm_apply_apply ⟨j, b⟩) (upperEntry B ⟨(i, j), hij⟩ a b).2
  right_inv x := by
    funext p
    change x (upperEntry B ⟨(B.coordinateBlock p.1.1, B.coordinateBlock p.1.2), p.2⟩
      (B.indexEquiv.symm p.1.1).2 (B.indexEquiv.symm p.1.2).2) = x p
    apply congrArg x
    apply Subtype.ext
    exact Prod.ext (B.indexEquiv.apply_symm_apply p.1.1) (B.indexEquiv.apply_symm_apply p.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem upperEntryCoordinates_radical (u : U) (p : UpperBlockPosition B) :
    upperEntryCoordinates B (B.radicalCoordinates F u) p = (u.val.val : Mat) p.1.1 p.1.2 := by
  change (u.val.val : Mat) (B.indexEquiv (B.indexEquiv.symm p.1.1))
    (B.indexEquiv (B.indexEquiv.symm p.1.2)) = _
  simp only [Equiv.apply_symm_apply]

private theorem upperMatrix_radicalCoordinates (u : U) :
    upperMatrix B (upperEntryCoordinates B (B.radicalCoordinates F u)) = (u.val.val : Mat) - 1 := by
  have hu : u.val.val ∈ B.unipotentSubgroup F := ⟨u.val, u.2, rfl⟩
  have hz := (mem_unipotentSubgroup_iff_distanceSupported B u.val.val).mp hu
  ext a b
  by_cases hab : B.coordinateBlock a < B.coordinateBlock b
  · have hn : a ≠ b := fun he => (lt_irrefl _ (he ▸ hab))
    simp only [upperMatrix, Matrix.of_apply, dite_eq_left hab, upperEntryCoordinates_radical,
      Matrix.sub_apply, Matrix.one_apply_ne hn, sub_zero]
  · rw [upperMatrix, Matrix.of_apply, dite_eq_right hab]
    exact (hz a b (by simpa only [Nat.add_zero] using Fin.le_def.mp (not_lt.mp hab))).symm

private theorem upperDisplacement_conj_linearPart (m : B.Levi F) :
    upperDisplacement B m =
      (upperEntryCoordinates B).toLinearMap ∘ₗ parabolicRadicalDisplacementLinearPart B m ∘ₗ
        (upperEntryCoordinates B).symm.toLinearMap := by
  let e : V ≃ₗ[F] (UpperBlockPosition B → F) := upperEntryCoordinates B
  let c := B.radicalCoordinates F
  have hL (u : U) :
      parabolicRadicalDisplacementLinearPart B m (c u) =
        c u - c (B.leviAction F m⁻¹ u) := by
    funext ij
    rw [Pi.sub_apply, parabolicRadicalDisplacementLinearPart_apply,
      B.radicalCoordinates_leviAction F, Pi.inv_apply, Pi.inv_apply, inv_inv]
  apply LinearMap.ext
  intro w
  obtain ⟨X, rfl⟩ := e.surjective w
  obtain ⟨u, rfl⟩ := c.surjective X
  funext p
  change upperDisplacement B m (e (c u)) p =
    e (parabolicRadicalDisplacementLinearPart B m (e.symm (e (c u)))) p
  rw [e.symm_apply_apply, hL, map_sub, Pi.sub_apply, upperDisplacement_apply,
    upperMatrix_radicalCoordinates]
  have hOne : linearAdjoint (B.leviEmbedding F m⁻¹) (1 : Mat) = 1 := by
    rw [linearAdjoint_apply, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hn : p.1.1 ≠ p.1.2 := fun he => (lt_irrefl _ (he ▸ p.2))
  rw [map_sub, hOne, Matrix.sub_apply, Matrix.one_apply_ne hn, sub_zero,
    upperEntryCoordinates_radical, linearAdjoint_apply]
  congr 1
  rw [upperEntryCoordinates_radical, ← map_inv]
  rfl

/-- The coordinate linear part has the determinant of the ordinary upper
displacement on the strictly block upper Lie algebra. -/
theorem det_parabolicRadicalDisplacementLinearPart (m : B.Levi F) :
    (parabolicRadicalDisplacementLinearPart B m).det =
      (twistedUpperRadicalOperator B (1 : F ≃ₐ[F] F) m).det := by
  rw [← det_upperDisplacement, upperDisplacement_conj_linearPart, LinearMap.det_conj]

end Coordinates

section Archimedean

variable {F : Type u} [NormedField F] [NormedAlgebra ℝ F] {n : ℕ} (B : BlockShape n)

/-- The square root of the upper parabolic modulus. The inverse determinant is
the modulus because the adjoint here acts on the opposite nilradical. -/
def archimedeanLeviHalfModulus (m : B.Levi F) : ℝ :=
  Real.sqrt (|Algebra.norm ℝ (lowerAdjoint B m).det|⁻¹)

omit [NormedAlgebra ℝ F] in
private theorem lowerAdjoint_det_ne_zero (m : B.Levi F) :
    (lowerAdjoint B m).det ≠ 0 := by
  rw [det_lowerAdjoint]
  refine Finset.prod_ne_zero_iff.mpr fun ij _ => ?_
  exact mul_ne_zero (pow_ne_zero _ (m ij.1).det_ne_zero)
    (pow_ne_zero _ ((m ij.2)⁻¹).det_ne_zero)

/-- The real radical determinant is nonzero at a Levi point with nonzero
relative discriminant, and its reciprocal absolute value is the product of
the inverse square-root discriminant weight and the half-modulus. -/
def ArchimedeanRadicalDiscriminantStatement [FiniteDimensional ℝ F] (m : B.Levi F) : Prop :=
  relativeParabolicDiscriminant B F m ≠ 0 →
    ((parabolicRadicalDisplacementLinearPart B m).restrictScalars ℝ).det ≠ 0 ∧
      |(((parabolicRadicalDisplacementLinearPart B m).restrictScalars ℝ).det)⁻¹| =
        (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B F m)|)⁻¹ *
          archimedeanLeviHalfModulus B m

variable [FiniteDimensional ℝ F]

theorem archimedeanLeviHalfModulus_pos (m : B.Levi F) :
    0 < archimedeanLeviHalfModulus B m :=
  Real.sqrt_pos.2 (inv_pos.mpr (abs_pos.mpr
    (Algebra.norm_ne_zero_iff.mpr (lowerAdjoint_det_ne_zero B m))))

theorem continuous_archimedeanLeviHalfModulus :
    Continuous (archimedeanLeviHalfModulus (F := F) B) := by
  have hdet : Continuous (fun m : B.Levi F => (lowerAdjoint B m).det) := by
    simp only [det_lowerAdjoint]
    refine continuous_finsetProd _ fun ij _ => ?_
    have hi : Continuous (fun m : B.Levi F => (m ij.1).val) :=
      Units.continuous_val.comp (continuous_apply ij.1)
    have hj : Continuous (fun m : B.Levi F => ((m ij.2)⁻¹).val) :=
      Units.continuous_val.comp (continuous_apply ij.2).inv
    exact (hi.matrix_det.pow _).mul (hj.matrix_det.pow _)
  let : IsModuleTopology ℝ F := isModuleTopologyOfFiniteDimensional
  have hNorm : Continuous (Algebra.norm ℝ : F → ℝ) :=
    Langlands.Plancherel.TorusNormKernel.continuous_algebraNorm
  exact Real.continuous_sqrt.comp ((hNorm.comp hdet).abs.inv₀ fun m =>
    abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (lowerAdjoint_det_ne_zero B m)))

private theorem twistedRelativeParabolicDiscriminant_real_one (m : B.Levi F) :
    twistedRelativeParabolicDiscriminant B (1 : F ≃ₐ[ℝ] F) m =
      Algebra.norm ℝ (relativeParabolicDiscriminant B F m) := by
  rw [twistedRelativeParabolicDiscriminant, relativeParabolicSigma_one,
    relativeParabolicDiscriminant, ← LinearMap.det_restrictScalars]
  rfl

private theorem det_real_radicalDisplacement (m : B.Levi F) :
    ((parabolicRadicalDisplacementLinearPart B m).restrictScalars ℝ).det =
      (twistedUpperRadicalOperator B (1 : F ≃ₐ[ℝ] F) m).det := by
  rw [LinearMap.det_restrictScalars, det_parabolicRadicalDisplacementLinearPart,
    ← LinearMap.det_restrictScalars]
  rfl

theorem archimedeanRadicalDiscriminant (m : B.Levi F) :
    ArchimedeanRadicalDiscriminantStatement B m := by
  intro hD
  let σ : F ≃ₐ[ℝ] F := 1
  let a := |((twistedOperator B σ m).restrict (twistedOperator_le_lowerLie B σ m)).det|
  let b := |(twistedUpperRadicalOperator B σ m).det|
  let D := |Algebra.norm ℝ (relativeParabolicDiscriminant B F m)|
  let c := |Algebra.norm ℝ (lowerAdjoint B m).det|
  have hprod : D = a * b := by
    change |Algebra.norm ℝ (relativeParabolicDiscriminant B F m)| = _
    rw [← twistedRelativeParabolicDiscriminant_real_one,
      twistedRelativeParabolicDiscriminant_eq_det_lower_mul_det_upper, abs_mul]
  have hweight : D = a ^ 2 * c := by
    have h := abv_twistedRelativeParabolicDiscriminant B σ m
      (NormedField.toAbsoluteValue ℝ) (l := 1) Nat.one_pos (by simp [σ])
    simpa only [NormedField.toAbsoluteValue_apply, Real.norm_eq_abs, σ,
      twistedRelativeParabolicDiscriminant_real_one, det_restrictScalars_lowerAdjoint,
      D, a, c] using h
  have hD₀ : D ≠ 0 := abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hD)
  have hab : a ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (hprod ▸ hD₀)
  have hb : b = a * c := mul_left_cancel₀ hab.1 (by
    rw [← hprod, hweight, pow_two, mul_assoc])
  have hsq : b ^ 2 = D * c := by
    rw [hprod, hb]
    ring
  have hsqrt : b = Real.sqrt D * Real.sqrt c := by
    rw [← Real.sqrt_mul (abs_nonneg _), ← hsq, Real.sqrt_sq (abs_nonneg _)]
  rw [det_real_radicalDisplacement]
  refine ⟨abs_ne_zero.mp hab.2, ?_⟩
  rw [abs_inv]
  change b⁻¹ = (Real.sqrt D)⁻¹ * Real.sqrt (c⁻¹)
  rw [hsqrt, Real.sqrt_inv, mul_inv_rev, mul_comm]

/-- The displacement scales the radical coordinate measure by the relative
discriminant weight times the upper parabolic half-modulus. -/
theorem map_parabolicRadicalDisplacement_archimedean
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
    (m : B.Levi F)
    (μ : (ij : B.UpperPair) → Measure (Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) F))
    (hμ : ∀ ij, (μ ij).IsAddHaarMeasure) (hD : relativeParabolicDiscriminant B F m ≠ 0) :
    ((Measure.pi μ).map (B.radicalCoordinates F).symm).map (parabolicRadicalDisplacement B m) =
      ENNReal.ofReal ((Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B F m)|)⁻¹ *
        archimedeanLeviHalfModulus B m) • (Measure.pi μ).map (B.radicalCoordinates F).symm := by
  obtain ⟨hne, hscale⟩ := archimedeanRadicalDiscriminant B m hD
  simpa only [hscale] using map_parabolicRadicalDisplacement_coordinateHaar B m μ hμ hne

end Archimedean

end Langlands.BaseChange
