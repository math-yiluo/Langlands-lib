import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Tame discriminant of one branch over a geometric disc -/

namespace Langlands.CommutativeAlgebra

universe u v w

/-- A finite separable branch of degree below the characteristic over a geometric disc
has discriminant order its degree minus one. -/
def TameBranchDiscriminantStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p]
    (L : Type v) [Field L] [Algebra (LaurentSeries k) L] [Algebra (PowerSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L]
    [Module.Finite (LaurentSeries k) L] [Algebra.IsSeparable (LaurentSeries k) L],
    Module.finrank (LaurentSeries k) L < p →
    ∀ {ι : Type w} [Fintype ι] [DecidableEq ι]
      (b : Module.Basis ι (PowerSeries k) (integralClosure (PowerSeries k) L)),
      (Algebra.discr (PowerSeries k) b).order = ↑(Module.finrank (LaurentSeries k) L - 1)

end Langlands.CommutativeAlgebra
