import Langlands.Endoscopy.LieGlobal.LocalPhase
import Langlands.Global.AdelicCoordinateInclusions
import Langlands.Global.RankinSelberg.UnequalAnalyticStatement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # The product of Weil indices in rational diagonal coordinates -/

noncomputable section

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.HeckeFunctionalEquation Theta

universe u w

/-- Local phase attached to the rational diagonal pairing and the finite component
of an adelic character. -/
def diagonalPhase {k : Type u} [Field k] [NumberField k] (ψ : AddChar (Adeles k) ℂ)
    {ι : Type w} [Fintype ι] (d : ι → k) (v : FinitePlace k) (x : ι → FiniteCompletion k v) : ℂ :=
  ψ (finiteAdditiveInclusion k v ((∑ i, algebraMap k (FiniteCompletion k v) (d i) * x i ^ 2) / 2))

/-- For any nonsingular rational diagonal pairing over a totally complex field,
the product of its local Weil indices is one. -/
def WeilProductStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k] [NumberField.IsTotallyComplex k]
    (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ {ι : Type w} [Fintype ι] (d : ι → k), (∀ i, d i ≠ 0) →
      (∀ v, IsCharacterOfSecondDegree (diagonalPhase ψ d v) ∧
        weilIndex (diagonalPhase ψ d v) = ∏ i, weilIndex (fun t : FiniteCompletion k v =>
          ψ (finiteAdditiveInclusion k v (algebraMap k (FiniteCompletion k v) (d i) * t ^ 2 / 2)))) ∧
      ∃ S : Finset (FinitePlace k),
        (∀ v ∉ S, weilIndex (diagonalPhase ψ d v) = 1) ∧
        ∀ T : Finset (FinitePlace k), S ⊆ T → ∏ v ∈ T, weilIndex (diagonalPhase ψ d v) = 1

end Langlands.Endoscopy.LieGlobal
