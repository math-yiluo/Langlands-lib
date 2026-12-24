import Langlands.Endoscopy.LieGlobal.PhaseSeparation
import Langlands.Endoscopy.LieGlobal.LocalPhase
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # The one-dimensional quadratic phase on the finite adeles -/

noncomputable section
open NumberField

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
open HarmonicAnalysis Theta

universe u

/-- The finite part of the phase for the scalar Gram matrix `1`. -/
def finiteHalfPhase {k : Type u} [Field k] [NumberField k] (ψ : AddChar (Adeles k) ℂ)
    (x : FiniteAdeles k) : ℂ :=
  finiteCharacter k ψ (algebraMap k (FiniteAdeles k) (2 : k)⁻¹ * (x * x))

/-- Self-duality and polarization over the finite adeles. For totally complex
fields with compact adelic quotient, the Weil index is one. -/
def FinitePhaseStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k] (ψ : AddChar (Adeles k) ℂ),
    IsStandardAdditiveCharacter k ψ →
      CompactOpenExhaustion (FiniteAdeles k) ∧
      IsCharacterOfSecondDegree (finiteHalfPhase ψ) ∧
      secondDegreeBicharacter (finiteHalfPhase ψ) = (fun x y => finiteCharacter k ψ (x * y)) ∧
      (∀ [IsTotallyComplex k] [CompactSpace (AdeleQuotient k)], weilIndex (finiteHalfPhase ψ) = 1)

end Langlands.Endoscopy.LieGlobal
