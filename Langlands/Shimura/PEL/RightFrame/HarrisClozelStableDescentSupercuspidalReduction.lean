import Langlands.Shimura.PEL.HarrisCMMatsushimaOccurrenceStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferSupercuspidalStatement

/-! # Supercuspidal stable descent from the automorphic transfer and Matsushima occurrence

The automorphic transfer supplies a finite adelic representation, a coefficient system,
and a small level. The Matsushima occurrence gives middle-degree occurrence for those
same data using admissibility, a nonzero fixed vector, and cohomological realization.
See `HarrisClozelStableDescentSupercuspidalReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

variable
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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- The supercuspidal automorphic transfer and Matsushima occurrence imply stable descent
with middle-degree occurrence. -/
def ClozelStableDescentOccurrenceSupercuspidalReductionStatement : Prop :=
  ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C →
    CMHarrisMatsushimaOccurrenceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry
      hRigid →
    ClozelStableDescentOccurrenceSupercuspidalStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry
      hRigid

/-- Compose the transfer and occurrence statements, passing supercuspidality at the
divided place to the transfer. -/
theorem clozelStableDescentOccurrenceSupercuspidal_of_automorphicTransfer_of_matsushima :
    ClozelStableDescentOccurrenceSupercuspidalReductionStatement.{wS, wR} D C
      preservation composition unitCoherence associativity comparison symmetry stability
      square universality dualityNaturality polarizationStability compatibility h htor
      q existence geometry hRigid := by
  intro hC hM i₁ i₂ i₃ hD hn v₀ hsplit hdiv hqs S P w hw hreg hcsd hloc hsuper χ hχ hSχ b hb
  dsimp only
  intro hCST hG T hT hlocal hinf hstab
  have transfer := @hC i₁ i₂ i₃ hD hn v₀ hsplit hdiv hqs S P w hw hreg hcsd hloc hsuper
    χ hχ hSχ b hb hCST hG
  with_unfolding_none have witnesses := transfer T hT hlocal hinf hstab
  obtain ⟨K, _, _, j, V, _, _, πf, W, _, _, _, ρ, U, ht, hfix, hcoh⟩ := witnesses
  exact ⟨K, _, _, j, V, _, _, πf, W, _, _, _, ρ, U, ht,
    hM hD hn K j V πf W ρ U ht.1 hfix hcoh⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
