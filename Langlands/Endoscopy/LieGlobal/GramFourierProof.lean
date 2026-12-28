import Langlands.Endoscopy.LieGlobal.GramFourier
import Langlands.HarmonicAnalysis.PadicRowFourierEquivarianceProof
import Langlands.HarmonicAnalysis.RowFourierCompatibilityProof

/-! # Normalization of the Fourier transform by the Gram determinant -/

noncomputable section
open scoped NNReal Matrix

namespace Langlands.Endoscopy.LieGlobal

open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe u

/-- The two copies of the square root cancel the Jacobian in Fourier inversion. -/
theorem padicGramFourier : GramFourierStatement.{u} := by
  intro p _ F T
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  let := T.sigmaCompactSpace
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  have : TotallyDisconnectedSpace F.Carrier := by
    let : NonarchimedeanRing F.Carrier := by
      convert! ValuativeRel.nonarchimedeanRing F.Carrier
      exact Valuation.toTopologicalSpace_eq _
    infer_instance
  intro ψ ν hν n B hs
  let e := pairingCharacter ψ B.val.toBilin'
  let d := T.normalizedAbsHom B.val.det
  let r := NNReal.sqrt d
  have hdet : B.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B.val).mp B.isUnit).ne_zero
  have hd : 0 < d := T.normalizedAbs_pos hdet
  have hr : 0 < r := NNReal.sqrt_pos.mpr hd
  have he : IsSelfDualBicharacter e :=
    isSelfDualBicharacter_pairingCharacter ψ (Matrix.isSymm_toBilin'_iff_isSymm.mpr hs)
      (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet)
  have hχ (a : F.Carrier) (ha : a ≠ 0) :
      ν.measure.map (fun x => a * x) = (T.normalizedAbsHom a)⁻¹ • ν.measure :=
    padicScalarHaarScaling F T ν.measure (Units.mk0 a ha)
  have hrow (f : (Fin n → F.Carrier) → ℂ) (x : Fin n → F.Carrier) :
      bicharacterFourier (rowMeasure ν n) e f x = rowFourierIntegral ψ ν n f (x ᵥ* B.val) := by
    rw [rowFourierIntegral_eq_bicharacterFourier]
    simp only [bicharacterFourier, e, pairingCharacter, Matrix.toBilin'_apply',
      Matrix.dotProduct_mulVec]
    rfl
  have hmul : B.val * (B⁻¹).valᵀ = 1 := by
    calc
      _ = B.valᵀ * (B⁻¹).valᵀ := by rw [hs]
      _ = _ := by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.transpose_one]
  have hμ : (r • rowMeasure ν n).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.nnreal_smul _ hr.ne'
  have hsd : selfDualMeasure e = r • rowMeasure ν n := by
    symm
    apply (eq_selfDualMeasure_iff he _).mp
    intro f hf x
    have hinv := ((rowFourierCompatibility ψ ν n hν).2 ⟨f, hf⟩).2 x
    change rowFourierIntegral ψ ν n (rowFourierIntegral ψ ν n f) x = f (-x) at hinv
    have hinner : bicharacterFourier (r • rowMeasure ν n) e f =
        fun y => ((r : ℝ) : ℂ) * bicharacterFourier (rowMeasure ν n) e f y :=
      funext (bicharacterFourier_smul_measure _ _ _ _)
    rw [hinner, bicharacterFourier_smul_measure, bicharacterFourier_const_mul,
      hrow, show bicharacterFourier (rowMeasure ν n) e f =
        (fun y => rowFourierIntegral ψ ν n f (y ᵥ* B.val)) from funext (hrow f),
      rowFourierIntegral_vecMul T.normalizedAbsHom ψ ν hχ B,
      Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one, hinv, ← mul_assoc,
      ← Complex.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt, ← mul_assoc,
      mul_inv_cancel₀, one_mul]
    exact_mod_cast hd.ne'
  refine ⟨hsd, ?_⟩
  intro f x
  change bicharacterFourier (selfDualMeasure e) e f x = _
  rw [hsd, bicharacterFourier_smul_measure, hrow, Real.coe_sqrt]
  rfl

end Langlands.Endoscopy.LieGlobal
