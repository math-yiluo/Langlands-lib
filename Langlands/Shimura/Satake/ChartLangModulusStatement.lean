import Langlands.LocalField.ResidueNormalization
import Langlands.Shimura.Satake.ChartRegularRepresentativeStatement
import Langlands.Shimura.Satake.ChartUnipotentLangHaarStatement

/-! # The Lang modulus of a regular diagonal chart point -/

noncomputable section

open NumberField IsDedekindDomain Langlands Langlands.Global.AdelicFunctoriality
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension NNReal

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
local instance langModulusStatementValuativeRel : ValuativeRel F :=
  Global.FiniteCompletion.valuativeRel p
local instance langModulusStatementLocalField : IsNonarchimedeanLocalField F :=
  Global.FiniteCompletion.isNonarchimedeanLocalField p

/-- The diagonal blocks of the Lang map at a regular diagonal point are invertible.
The square of their modulus is the product over all positive-height entries. -/
def ChartLangModulusStatement [IsScalarTower E K A]
    (c : UnramifiedChart σ p n) (_hp : IsUnramifiedAt p K) : Prop :=
  ∀ (t : c.torus) (a : Places → Fin n → Fˣ), HasChartDiagonal c t a →
    (∀ w, Function.Injective (a w)) →
    ∃ D : ∀ d : Fin n, chartSkewHeight c d ≃ₗ[F] chartSkewHeight c d,
      (∀ d (X : chartSkewHeight c d), (D d X).1 = X.1 - chartAdInv c t X.1) ∧
      ((chartBlocksModulus c D : ℝ≥0) : ℝ) ^ 2 =
        ∏ w, ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          LocalField.residueNormalizedAbsoluteValue F (1 - (a w j : F) / (a w i : F)) ^
            inertiaDegree w

end Langlands.Shimura.KottwitzUnramified.Satake
