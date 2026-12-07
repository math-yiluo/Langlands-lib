import Langlands.Shimura.Unitary.UnitarySatakeImageStatement
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # The polynomial of the normalized unitary position values -/

noncomputable section

open NumberField Polynomial
open scoped Polynomial

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global.AdelicFunctoriality KottwitzUnramified SatakeAlgebra

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}

local notation "Λ₀" => unitaryCocharacters E K p n

/-- The normalization of the position indexed by `k` at the place `w`. -/
def unitaryPositionFactor (w : FinitePlacesAbove K p) (k : Fin n) : ℂˣ :=
  (complexSqrtPrime p).1 ^ ((inertiaDegree w : ℤ) * ((n : ℤ) - 1 - 2 * (k : ℤ)))

variable (E n) in
/-- The polynomial whose roots are the normalized position monomials. -/
def unitaryPositionPolynomial (w : FinitePlacesAbove K p) :
    (AddMonoidAlgebra ℂ Λ₀)[X] :=
  ∏ k : Fin n, (X - C (AddMonoidAlgebra.single
    ⟨positionCocharacter E p n w k, positionCocharacter_snd (E := E) w k⟩
    (unitaryPositionFactor w k : ℂ)))

variable {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)

/-- The coefficients satisfy the twisted Weyl relation and evaluate to the coefficients of
the polynomial of the literal normalized position values. -/
def UnitaryPositionPolynomialStatement : Prop :=
  (∀ (w : FinitePlacesAbove K p) (j : ℕ),
    HasTwistedCoefficients weylAct chartWeylFactor
      (unitaryCocharacterAlgebraInclusion ((unitaryPositionPolynomial E n w).coeff j))) ∧
  ∀ (ξ : unitaryTorus c →* ℂˣ) (w : FinitePlacesAbove K p),
    (unitaryPositionPolynomial E n w).map (unitaryCocharacterEvaluation c ξ).toRingHom =
      ∏ k : Fin n, (X - C (unitaryPositionValue c (complexSqrtPrime p) ξ w k : ℂ))

end Langlands.Shimura.CentralSimpleUnitaryData
