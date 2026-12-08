import Langlands.Shimura.Satake.ChartLangModulusStatement
import Langlands.Shimura.Unitary.KottwitzBaseChange

/-! # Weyl change of the regular diagonal Lang modulus -/

open NumberField IsDedekindDomain WithZero Langlands.Global.AdelicFunctoriality
open scoped Valued WithZero NNReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "F" => p.adicCompletion ℚ
local notation "Places" => FinitePlacesAbove K p

/-- Permuting the entries of a regular diagonal point changes its Lang modulus
by the stated power of the positive square root of the rational prime. -/
def ChartLangWeylModulusStatement [IsScalarTower E K A]
    (c : UnramifiedChart σ p n) (_hp : IsUnramifiedAt p K) : Prop :=
  ∀ (m : localCocharacters E K p n) (s : localWeylGroup E K p n) (t t' : c.torus)
    (a : Places → Fin n → Fˣ),
    HasChartDiagonal c t a → HasChartDiagonal c t' (fun w i => a w ((s.1 w)⁻¹ i)) →
    (∀ w, Function.Injective (a w)) → (∀ w i, Valued.v (a w i : F) = exp (-m.1.1 w i)) →
    ∃ (D D' : ∀ d : Fin n, chartSkewHeight c d ≃ₗ[F] chartSkewHeight c d),
      (∀ d (X : chartSkewHeight c d), (D d X).1 = X.1 - chartAdInv c t X.1) ∧
      (∀ d (X : chartSkewHeight c d), (D' d X).1 = X.1 - chartAdInv c t' X.1) ∧
      ((chartBlocksModulus c D' : ℝ≥0) : ℝ) = Real.sqrt (residuePrime p : ℝ) ^
        weylExponent s m * ((chartBlocksModulus c D : ℝ≥0) : ℝ)

end Langlands.Shimura.KottwitzUnramified.Satake
