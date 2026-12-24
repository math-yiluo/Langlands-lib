import Langlands.Endoscopy.LieGlobal.PhaseSeparation
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # An archimedean test over a totally complex field -/

open NumberField MeasureTheory
open scoped Classical

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal.EqualAnalytic

universe u

/-- For diagonal rational coordinates over a totally complex field the
inverse-phase integral can be made strictly positive with the Fourier
phase integral simultaneously real and nonnegative. -/
def ArchPhaseStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k] [IsTotallyComplex k]
    {n : ℕ} (B : RationalGL k n) (d : Fin n → k), B.val = Matrix.diagonal d →
    ∀ b : k, b ≠ 0 →
      ∃ (g : SchwartzMap (ArchRow k n) ℂ) (r s : ℝ), 0 < r ∧ 0 ≤ s ∧
        inversePhaseIntegral volume (archGramCharacter B b) g = (r : ℂ) ∧
        phaseResponse volume (archGramCharacter B b) g = (s : ℂ)

end Langlands.Endoscopy.LieGlobal
