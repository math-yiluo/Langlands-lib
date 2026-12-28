import Langlands.Group.GL.NormalizedCharacter
import Langlands.HarmonicAnalysis.Bicharacter.Instances
import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier
import Langlands.HarmonicAnalysis.RowFourier
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Fourier measure in local Gram coordinates -/

noncomputable section
open scoped NNReal Matrix

namespace Langlands.Endoscopy.LieGlobal

open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe u

/-- The self-dual measure of a symmetric Gram matrix and the resulting Fourier
integral, with the residue-normalized absolute value of the determinant. -/
def GramFourierStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    haveI : TotallyDisconnectedSpace F.Carrier := by
      let : NonarchimedeanRing F.Carrier := by
        convert! ValuativeRel.nonarchimedeanRing F.Carrier
        exact Valuation.toTopologicalSpace_eq _
      infer_instance
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier),
      IsSelfDual ψ ν → ∀ {n : ℕ} (B : GeneralLinear n F.Carrier), B.valᵀ = B.val →
      let e := pairingCharacter ψ B.val.toBilin'
      let d := T.normalizedAbsHom B.val.det
      selfDualMeasure e = NNReal.sqrt d • rowMeasure ν n ∧
        ∀ (f : (Fin n → F.Carrier) → ℂ) (x : Fin n → F.Carrier),
          bicharacterFourier (selfDualMeasure e) e f x =
            (Real.sqrt (T.normalizedAbs B.val.det) : ℂ) * rowFourierIntegral ψ ν n f (x ᵥ* B.val)

end Langlands.Endoscopy.LieGlobal
