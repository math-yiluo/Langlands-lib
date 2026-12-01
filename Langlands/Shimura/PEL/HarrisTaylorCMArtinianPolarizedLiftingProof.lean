import Langlands.Shimura.PEL.HarrisTaylorCMArtinianPolarizedCohomology
import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareTensorQuotient

/-! # Artinian lifting of the division-case Harris polarized rational action -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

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

omit [IsCMField F] in
/-- **Artinian lifting of the division-case Harris polarized rational action.**
For a division algebra, the normalized positive polarized rational action over the
smaller local Artinian ring lifts along every elementary surjection of local
Artinian rings, with actual reduction equivariantly rationally isometric to the
given representative. -/
theorem divisionCMPolarizedActionArtinianLifting :
    DivisionCMPolarizedActionArtinianLiftingStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality :=
  divisionCMPolarizedActionArtinianLifting_of_poincareTensor D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    (artinianPoincareTensor _)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
