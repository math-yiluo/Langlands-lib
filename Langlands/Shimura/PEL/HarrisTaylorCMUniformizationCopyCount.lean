import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.Shimura.Unitary.DivisionCondition

/-! # The number of copies in the complex uniformization of the Harris CM tower

A complex uniformization `CMHarrisComplexUniformization` of the Library's Harris CM tower
identifies the complex points `X_V(ℂ)` of each geometric level with `I × Sh_V(ℂ)` for a finite
nonempty index type `I`. Harris and Taylor (*The Geometry and Cohomology of Some Simple Shimura
Varieties*, 2001, §III.1, printed p. 92) describe `X_V(ℂ)` as the disjoint union of
`# ker¹(ℚ, G)` copies of `Sh_V(ℂ)`. This file states that the index type of every complex
uniformization has `|ker¹(ℚ, G)|` elements, for the rational group scheme `G` of the algebra
with involution. It states the result and does not prove it.

See `HarrisTaylorCMUniformizationCopyCount.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality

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
  [Module.Finite ℚ A]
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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)

/-- **The number of copies in the complex uniformization** (from Kottwitz 1992, §§7–8,
and Harris–Taylor 2001, §III.1, printed p. 92). Assume that `A` is a division algebra.
For every complex uniformization `u` of the
Harris CM tower, which identifies the complex points `X_V(ℂ)` of each geometric level with
`I × Sh_V(ℂ)`, the index type `I = u.index` has as many elements as the kernel
`ker¹(ℚ, G) = ker(H¹(ℚ, G) → ∏_v H¹(ℚ_v, G))` of the localization maps in Galois cohomology,
for the rational group scheme `G` of the algebra with involution. -/
def CMHarrisUniformizationCopyCountStatement : Prop :=
  D.IsDivision →
  ∀ u : CMHarrisComplexUniformization D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q,
    Nat.card u.index =
      Nat.card (Langlands.GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
