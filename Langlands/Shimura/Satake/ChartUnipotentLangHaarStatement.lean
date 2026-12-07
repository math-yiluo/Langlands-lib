import Langlands.Global.FiniteCompletionLocalField
import Langlands.Shimura.Satake.ChartSkewHeightStatement
import Langlands.Shimura.Satake.ChartUnipotentTriangularStatement
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! # The unipotent Lang map and Haar measure -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension NNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "F" => p.adicCompletion ℚ

local instance langHaarStatementValuativeRel : ValuativeRel F :=
  Langlands.Global.FiniteCompletion.valuativeRel p
local instance langHaarStatementLocalField : IsNonarchimedeanLocalField F :=
  Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField p

variable (c : UnramifiedChart σ p n)

/-- Product of the local absolute values of the determinants on the height blocks. -/
def chartBlocksModulus (D : ∀ d : Fin n, chartSkewHeight c d ≃ₗ[F] chartSkewHeight c d) : ℝ≥0 :=
  ∏ d, distribHaarChar F (LinearEquiv.det (D d))

/-- If the Lang map has invertible linear parts on the height blocks, its
Haar pushforward scale is the inverse of their determinant modulus. The
same Haar measure works for every such torus point. -/
def ChartUnipotentLangHaarStatement : Prop :=
  ∀ [MeasurableSpace (chartUnipotent c)] [BorelSpace (chartUnipotent c)],
    ∃ μ : Measure (chartUnipotent c), μ.IsHaarMeasure ∧
      ∀ (t : c.torus) (D : ∀ d : Fin n, chartSkewHeight c d ≃ₗ[F] chartSkewHeight c d),
        (∀ d (X : chartSkewHeight c d), (D d X).1 = X.1 - chartAdInv c t X.1) →
        ∃ e : chartUnipotent c ≃ₜ chartUnipotent c,
          (∀ u, t.1 * (e u).1 = (u⁻¹ : chartUnipotent c).1 * t.1 * u.1) ∧
          Measure.map e μ = (chartBlocksModulus c D)⁻¹ • μ

end Langlands.Shimura.KottwitzUnramified.Satake
