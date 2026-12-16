import Langlands.Ngo.ToralQuotient
import Langlands.Endoscopy.Nonstandard.LatticeCoefficientAOne

/-! # The split toral quotient in simply connected type A₁ -/

open Langlands.Endoscopy.Nonstandard

universe u

namespace Langlands.Ngo

/-- In characteristic different from two, the simply connected A₁ quotient
is the squaring map with free basis `1, x` and reduced branch divisor. -/
def ToralRankOneStatement : Prop :=
  ∀ (k : Type u) [Field k] (_ : (2 : k) ≠ 0),
    let x := toralLinear k (1 : ℤ)
    let B := toralInvariants k AOne.datum
    (∃ e : Polynomial k ≃ₐ[k] B, (e Polynomial.X).val = x ^ 2 ∧
      rootDiscriminant k AOne.datum = -4 * e Polynomial.X) ∧
    (∀ f : toralAlgebra k ℤ, ∃! ab : B × B, f = ab.1.val + ab.2.val * x) ∧
    (Ideal.span {rootDiscriminant k AOne.datum}).IsPrime

end Langlands.Ngo
