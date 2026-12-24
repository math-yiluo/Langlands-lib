import Langlands.Endoscopy.LieGlobal.PhaseSeparation
import Langlands.Endoscopy.LieGlobal.LocalPhase
import Langlands.Global.AdelicCoordinateInclusions

/-! # Local factors of the scalar finite-adelic Weil index -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
open Global.HeckeFunctionalEquation HarmonicAnalysis Theta

universe u

/-- The scalar half-square phase using the component of the given global character at `v`. -/
def localHalfPhase {k : Type u} [Field k] [NumberField k] (ψ : AddChar (Adeles k) ℂ)
    (v : FinitePlace k) (x : FiniteCompletion k v) : ℂ :=
  ψ (finiteAdditiveInclusion k v (algebraMap k (FiniteCompletion k v) (2 : k)⁻¹ * (x * x)))

/-- The scalar finite-adelic index is the product over any sufficiently large
finite set of places. Every omitted factor is one. -/
def PhaseFactorizationStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k] (ψ : AddChar (Adeles k) ℂ),
    IsStandardAdditiveCharacter k ψ →
    (∀ v, IsCharacterOfSecondDegree (localHalfPhase ψ v)) ∧
    ∃ S : Finset (FinitePlace k),
      (∀ v ∉ S, weilIndex (localHalfPhase ψ v) = 1) ∧
      ∀ T : Finset (FinitePlace k), S ⊆ T →
        ∏ v ∈ T, weilIndex (localHalfPhase ψ v) =
          weilIndex (fun x : FiniteAdeles k =>
            finiteCharacter k ψ (algebraMap k (FiniteAdeles k) (2 : k)⁻¹ * (x * x)))

end Langlands.Endoscopy.LieGlobal
