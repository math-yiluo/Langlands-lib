import Langlands.Shimura.PEL.HarrisTaylorCMRepresentabilityStatement

/-! # Relative dimension of the Harris CM level schemes

Every scheme representing the Harris CM moduli problem at a sufficiently small level is smooth
of relative dimension `n - 1` over `F` (Harris–Taylor 2001, §III.1; Kottwitz, JAMS 1992, §5).
See `HarrisTaylorCMLevelDimensionStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

/-- **Dimension of the level schemes** (Harris–Taylor 2001, §III.1, printed pp. 91–92;
Kottwitz, JAMS 1992, §5, printed p. 391): under the division hypothesis on `A` and the
hypothesis `3 ≤ n` or a second real place, every scheme `S_U` representing the Harris CM
moduli problem at a sufficiently small level `U` is smooth of relative dimension `n - 1`
over `F`. The relative dimension is `Σ_τ p_τ q_τ` for the signatures `(1, n - 1)` at the
distinguished real place and `(0, n)` at the others, in Harris–Taylor's convention. The charts
`C` use the negated, positive-first forms `(n - 1, 1)` and `(n, 0)`, which give the same
adjoint involutions and the same products `p_τ q_τ`. The statement keeps only the hypotheses
of `CMHarrisKottwitzCohomologyDegreeBoundStatement`, not the finite-place assumptions of
Harris–Taylor §I.7. -/
def CMLevelRelativeDimensionStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (U : SmallCMLevel D)
    (R : CMLevelRepresentation D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor U),
    SmoothOfRelativeDimension (n - 1) R.base.obj.hom

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
