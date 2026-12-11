import Langlands.BaseChange.NormalizedParabolicConstantTerm
import Langlands.BaseChange.WeylHaarScaling
import Langlands.Group.GL.BlockUnipotentProductMeasure
import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling
import Langlands.HarmonicAnalysis.PadicRectangularHaarScalingProof

/-! # Left multiplication on the upper block coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped NNReal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)

/-- In the coordinates `u = 1 + X`, send each block `Xᵢⱼ` to `ℓᵢ Xᵢⱼ`. -/
def radicalLeftScale (ℓ : B.Levi F) (u : B.unipotentRadical F) : B.unipotentRadical F :=
  (B.radicalCoordinates F).symm fun ij =>
    (ℓ ij.val.1).val * B.radicalCoordinates F u ij

/-- The residue-normalized determinant of left multiplication on the upper blocks. -/
def radicalLeftDeterminantAbs (ℓ : B.Levi F) : ℝ≥0 :=
  ∏ ij : B.UpperPair, residueAbsoluteNNReal F (ℓ ij.val.1).val.det ^ B.size ij.val.2

theorem continuous_radicalLeftScale (ℓ : B.Levi F) :
    Continuous (radicalLeftScale B ℓ) :=
  (B.continuous_radicalCoordinates_symm F).comp
    (continuous_pi fun ij => continuous_const.matrix_mul
      ((continuous_apply ij).comp (B.continuous_radicalCoordinates F)))

variable [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]

/-- Haar measure on the radical is multiplied by the inverse determinant factor
under upper-block left multiplication. This is the change of variables in IV.4. -/
def ParabolicRadicalLeftScalingStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (B : BlockShape n) [MeasurableSpace (B.unipotentRadical F)]
    [BorelSpace (B.unipotentRadical F)] : Prop :=
  ∀ (ℓ : B.Levi F) (μ : Measure (B.unipotentRadical F)) [μ.IsHaarMeasure],
    μ.map (radicalLeftScale B ℓ) = (radicalLeftDeterminantAbs B ℓ)⁻¹ • μ

theorem map_radicalLeftScale : ParabolicRadicalLeftScalingStatement (F := F) B := by
  intro ℓ μ _
  classical
  let := LocalGalois.localNormedField F
  let : SecondCountableTopology F := GeneralLocalField.secondCountableTopology F
  let : MeasurableSpace F := borel _
  let : BorelSpace F := ⟨rfl⟩
  let Block (ij : B.UpperPair) := Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) F
  let : ∀ ij, BorelSpace (Block ij) := fun ij =>
    inferInstanceAs (BorelSpace (Fin (B.size ij.val.1) → Fin (B.size ij.val.2) → F))
  let : ∀ ij, SecondCountableTopology (Block ij) := fun ij =>
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.val.1) → Fin (B.size ij.val.2) → F))
  let : ∀ ij, LocallyCompactSpace (Block ij) := fun ij =>
    inferInstanceAs (LocallyCompactSpace (Fin (B.size ij.val.1) → Fin (B.size ij.val.2) → F))
  let : BorelSpace (B.RadicalCoordinates F) := Pi.borelSpace
  let : SecondCountableTopology (B.unipotentRadical F) :=
    (B.radicalCoordinatesHomeomorph F).secondCountableTopology
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := B.unipotentRadicalLocallyCompactSpace F
  let ν (ij : B.UpperPair) : Measure (Block ij) := Measure.addHaar
  let : ∀ ij, (ν ij).IsAddHaarMeasure := fun _ => inferInstance
  let : ∀ ij, SigmaFinite (ν ij) := fun _ => inferInstance
  let f (ij : B.UpperPair) (X : Block ij) : Block ij := (ℓ ij.val.1).val * X
  let c (ij : B.UpperPair) : ℝ≥0 :=
    (residueAbsoluteNNReal F (ℓ ij.val.1).val.det ^ B.size ij.val.2)⁻¹
  have hf (ij : B.UpperPair) : Measurable (f ij) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hscale (ij : B.UpperPair) : (ν ij).map (f ij) = c ij • ν ij := by
    simpa only [f, c, Matrix.mul_one, Matrix.det_one, map_one, one_pow, mul_one, Fintype.card_fin]
      using haarMeasure_map_rectangular (Measure.addHaar : Measure F)
        (residueAbsoluteNNReal F) (map_mul_residueAbsolute F _) (ν ij)
        (ℓ ij.val.1).val 1 (Matrix.GeneralLinearGroup.det_ne_zero _) (by simp)
  let : ∀ ij, SigmaFinite ((ν ij).map (f ij)) := fun ij => by
    rw [hscale]
    infer_instance
  have hprod : (Measure.pi ν).map (fun X ij => f ij (X ij)) =
      (radicalLeftDeterminantAbs B ℓ)⁻¹ • Measure.pi ν := by
    rw [Measure.pi_map_pi (fun ij => (hf ij).aemeasurable)]
    simp_rw [hscale]
    rw [pi_nnreal_smul, radicalLeftDeterminantAbs, Finset.prod_inv_distrib]
  let e := B.radicalCoordinatesHomeomorph F
  let ρ := B.radicalCoordinateMeasure F ν
  have : ρ.IsHaarMeasure := B.radicalCoordinateMeasure_isHaar F ν
  have hL : Measurable (radicalLeftScale B ℓ) := (continuous_radicalLeftScale B ℓ).measurable
  have hcoord : radicalLeftScale B ℓ ∘ e.symm = e.symm ∘ (fun X ij => f ij (X ij)) := by
    funext X
    change (B.radicalCoordinates F).symm
        (fun ij => (ℓ ij.val.1).val *
          B.radicalCoordinates F ((B.radicalCoordinates F).symm X) ij) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hF : Measurable (fun (X : B.RadicalCoordinates F) ij => f ij (X ij)) :=
    measurable_pi_iff.mpr (fun ij => (hf ij).comp (measurable_pi_apply ij))
  have hρ : ρ.map (radicalLeftScale B ℓ) = (radicalLeftDeterminantAbs B ℓ)⁻¹ • ρ := by
    change ((Measure.pi ν).map e.symm).map _ = _
    rw [Measure.map_map hL e.symm.measurable, hcoord,
      ← Measure.map_map e.symm.measurable hF, hprod,
      Measure.map_smul _ e.symm.measurable.aemeasurable]
    rfl
  have hμρ := Measure.isMulLeftInvariant_eq_smul μ ρ
  rw [hμρ, Measure.map_smul _ hL.aemeasurable, hρ, smul_comm]

end Langlands.BaseChange
