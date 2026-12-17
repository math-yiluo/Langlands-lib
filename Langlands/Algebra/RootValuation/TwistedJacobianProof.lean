import Langlands.Algebra.RootValuation.TwistedChainRuleProof
import Langlands.Algebra.RootValuation.TwistedIndexProof

/-! # The order of the Jacobian on a twisted Cartan stratum -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

open Module AffineJet MvPolynomial
open scoped ENat

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}

/-- Each coefficient of the evaluated polynomial is the form applied to the
corresponding coefficient of the vector series. -/
theorem coeff_eval_formPolynomial (B : Basis (Fin n) k V) (a : V →ₗ[k] k) (y : ℕ → V) (r : ℕ) :
    PowerSeries.coeff r (eval₂Hom PowerSeries.C (seriesCoordinates B y) (formPolynomial B a)) =
      a (y r) := by
  simp only [formPolynomial, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X',
    PowerSeries.coeff_C_mul, seriesCoordinates, PowerSeries.coeff_mk]
  conv_rhs => rw [← B.sum_repr (y r), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem split_order [Fintype I] (B : Basis (Fin n) k V) (α : I → V →ₗ[k] k)
    (p : MvPolynomial (Fin n) k) (c : kˣ)
    (hp : p ^ 2 = C (c : k) * ∏ i, formPolynomial B (α i))
    {w : V ≃ₗ[k] V} {ζ : k} {m : I → ℕ} {y : ℕ → V} (hy : y ∈ cartanStratum α w ζ m) :
    2 • (eval₂ PowerSeries.C (seriesCoordinates B y) p).order = ↑(∑ i, m i) := by
  let ev := eval₂Hom PowerSeries.C (seriesCoordinates B y)
  have hform (i : I) : (ev (formPolynomial B (α i))).order = ↑(m i) := by
    rw [PowerSeries.order_eq_nat]
    simp only [ev, coeff_eval_formPolynomial]
    exact ⟨(hy.2 i).2, (hy.2 i).1⟩
  have hc : (ev (C (c : k))).order = 0 :=
    PowerSeries.order_zero_of_isUnit ((c.isUnit.map C).map ev)
  change 2 • (ev p).order = _
  rw [← PowerSeries.order_pow, ← map_pow, hp, map_mul, map_prod,
    PowerSeries.order_mul, hc, zero_add, PowerSeries.order_prod, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hform i

/-- On a twisted stratum, the doubled order after expansion is the sum of
the prescribed orders of the forms and the conductor times the period. -/
theorem twistedJacobian : TwistedJacobianStatement := by
  intro k V I _ _ _ _ _ α w ζ ℓ n E B M hM hw f g hg hdet m x hx
  obtain ⟨c, hc⟩ := hdet
  have hJ := split_order B α _ c hc hx
  have hE := twistedIndex k V w ζ ℓ n E B M hM hw
  have hchain := (twistedChainRule k V w ζ ℓ n E B f g hg x).2
  rw [mul_smul, hchain, smul_add, hJ, Nat.cast_add, ← hE, Nat.cast_mul,
    nsmul_eq_mul, Nat.cast_ofNat]

end Langlands.RootValuation
