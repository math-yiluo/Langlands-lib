import Langlands.Endoscopy.Tempered.CycleDescentStatement
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraStatement
import Mathlib.FieldTheory.Separable

/-! # Rational classes in separable twisted norm fibers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered TraceFormula
universe i

/-- Each nonempty fiber is specified by a separable norm polynomial.
The finite representative lists may have length zero. -/
def TwistedNormClassesStatement : Prop :=
  ∀ {E : Type} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (n : ℕ) (θ : MulAut (GeneralLinear n E)),
    Function.Involutive θ →
    ∀ {I : Type i} (N : I → GeneralLinear n E → Prop),
      (∀ i x, N i x → (x * θ x).val.charpoly.Separable ∧
        ∀ y, N i y ↔ (y * θ y).val.charpoly = (x * θ x).val.charpoly) →
      ∃ (k : I → ℕ) (rep : ∀ i, Fin (k i) → GeneralLinear n E),
        IsClassSystem θ.toMonoidHom N rep

end Langlands.Endoscopy.Generic
