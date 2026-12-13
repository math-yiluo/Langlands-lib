import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzPurityFromGoodReduction
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientLocalWeight

/-! # Pointwise purity of the Harris coefficients on a smooth proper model -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory IsLocalRing Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Global AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Shimura.Coefficients Langlands.Shimura.PEL.HarrisKottwitz

open private coefficientPrime_ne_zero_in_residue from Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzPurityFromGoodReduction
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

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option maxHeartbeats 8000000 in
/-- The closed-fibre Harris coefficients have pointwise weight given by the
central scalar character at every coefficient place. -/
theorem cmHarrisCoefficientPointwisePurity :
    CMHarrisCoefficientPointwisePurityStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro w hw v ℓ M lam
  let := harrisCoefficientComponentAlgebra K ℓ lam
  by_cases hv : (harrisCoefficientPrime ℓ : 𝓞 F) ∈ v.asIdeal
  · exact cmHarrisCoefficientPointwisePure_of_residuePrime D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry U (hRigid U) ℓ hv M lam w
  apply coefficientModel_isPointwisePure_of_unramifiedGenericPointFrobenius v M (FiniteCompletion K lam.1) w
  intro j hj s hs hunr hσ ι
  have hweight : ρ.HasRationalScalarWeight w := fun t x => hw _ t rfl x
  exact cmHarrisCoefficientPoint_hasWeilEigenvalues_of_unramified D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ ℓ existence geometry (hRigid U)
    v s hs hσ hweight hj (coefficientPrime_ne_zero_in_residue v ℓ hv) hunr lam ι

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
