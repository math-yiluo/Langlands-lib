import Langlands.Shimura.Unitary.UnitaryBaseChangeNorm

/-! # Evaluation of the Satake pushforward against arbitrary weights -/
noncomputable section

set_option autoImplicit false
open NumberField Langlands.Global

namespace Langlands.Shimura.UnitaryFundamentalLemma
open KottwitzUnramified KottwitzLocal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}

/-- Evaluate on the exponent lattice after dividing out the unitary half modulus. -/
def exponentWeight (W : Exponents K n p → ℂ) : (Exponents K n p →₀ ℂ) →+ ℂ :=
  Finsupp.liftAddHom fun a => AddMonoidHom.mulRight
    (W a / (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ (-rhoPairing a))

omit [IsTotallyComplex K] in
theorem exponentWeight_single (W : Exponents K n p → ℂ) (a : Exponents K n p) (z : ℂ) :
    exponentWeight W (Finsupp.single a (z * (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^
      (-rhoPairing a))) = z * W a := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn := zpow_ne_zero (-rhoPairing a) (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp)).ne')
  rw [exponentWeight, Finsupp.liftAddHom_apply_single, AddMonoidHom.mulRight_apply, mul_assoc,
    mul_div_cancel₀ _ hn]

/-- The normalized Satake identity equates the two unnormalized weighted sums when the
linear weight is pulled back along the norm of exponents. -/
theorem UnitarySphericalBaseChange.sum_weight (B : UnitarySphericalBaseChange c)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)) (W : Exponents K n p → ℂ) :
    (∑ q ∈ (B.hom φ).1.support, ((B.hom φ).1 q : ℂ) * W (B.unitaryIwasawa.exponent q)) =
      ∑ q ∈ φ.1.support, (φ.1 q : ℂ) * W (normExponents E (B.linearIwasawa.exponent q)) := by
  have h := congrArg (exponentWeight W) (B.satake_eq φ)
  simp only [unitarySatake, linearSatake, Finsupp.sum, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, map_sum, exponentWeight_single] at h
  refine h.trans (Finset.sum_congr rfl fun q _ => ?_)
  rw [← unitarySatakeWeight_normExponents (E := E) (B.linearIwasawa.exponent q), exponentWeight_single]

end Langlands.Shimura.UnitaryFundamentalLemma
