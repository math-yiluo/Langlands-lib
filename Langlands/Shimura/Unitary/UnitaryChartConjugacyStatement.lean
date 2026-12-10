import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemma

/-! # Regular conjugacy and norms in unitary chart coordinates -/

open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open KottwitzUnramified

/-- At a regular point of the unitary group, stable conjugacy and twisted norm matching
are ordinary conjugacy tests in the linear chart group. -/
def UnitaryChartConjugacy : Prop :=
  ∀ (E K A : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    (n : ℕ) (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (gamma : UnitaryPoints p D), IsUnitaryRegularSemisimple c gamma →
    (∀ x : UnitaryPoints p D, IsUnitaryStablyConjugate gamma x ↔
      ∃ h : LinearPoints K n p, MulAut.conj h (chartUnit c gamma) = chartUnit c x) ∧
    (∀ δ : LinearPoints K n p, IsUnitaryNormOf c gamma δ ↔
      ∃ h : LinearPoints K n p, MulAut.conj h (chartUnit c gamma) = twistedNorm c δ)

end Langlands.Shimura.UnitaryFundamentalLemma
