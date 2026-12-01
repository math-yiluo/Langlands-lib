import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleReduction
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaLevelFiniteContinuous

/-!
# Reduction of the admissibility of the CM `λ`-adic tower to statements on étale cohomology

The fixed-vector comparison, admissibility and Galois continuity of the CM `λ`-adic tower
cohomology `H^d(S, W)_λ` (`CMHarrisLambdaTowerAdmissibleContinuousStatement`) follow from the
normal-level invariants statement `CMHarrisLambdaNormalInvariantsStatement` together with, at every
small CM level `U`, the finiteness and Galois smoothness of the torsion-stage cohomology of the
geometric level `X̄_U` and the `ℓ`-adic finite generation statement on `X̄_U`. See
`HarrisTaylorCMLambdaAdmissibleCohomologyReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Cohomology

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

variable (l : FinitePlacesAbove K p) (degree : ℕ)

/-- Reduction of `CMHarrisLambdaTowerAdmissibleContinuousStatement` to statements on étale
cohomology: the normal-level invariants statement `CMHarrisLambdaNormalInvariantsStatement`
together with, at every small CM level `U` (and allowed to use that `A` is a division algebra),
the `ℓ`-adic finite generation statement on the geometric level `X̄_U`, finiteness of the
torsion-stage cohomology `H^d(X̄_U, W_r)` and smoothness of the Galois action on it, for the
coefficient prime `ℓ` below `p`, give the fixed-vector comparison and admissibility of the
`λ`-adic tower and the continuity of the Galois action on its compact open fixed vectors. -/
theorem cmHarrisLambdaTowerAdmissibleContinuous_of_cohomologyStatements
    (hN : CMHarrisLambdaNormalInvariantsStatement D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q p ρ existence geometry hRigid l degree)
    (hAFG : (∀ a : A, a ≠ 0 → IsUnit a) → ∀ U : SmallCMLevel D,
      DivisibleSystem.EtaleAdicFiniteGenerationStatement
        ((cmGeometricSchemeTower D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p) (harrisCoefficientPrime p))
    (hfin : (∀ a : A, a ≠ 0 → IsUnit a) → ∀ U : SmallCMLevel D,
      HarrisCMCohomology.HarrisCMCohomologyFiniteStatement D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
        q U ρ p (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) existence geometry
        (hRigid U))
    (hsm : (∀ a : A, a ≠ 0 → IsUnit a) → ∀ U : SmallCMLevel D,
      HarrisCMCohomology.HarrisCMGaloisCohomologySmoothStatement D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
        q U ρ p (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) existence geometry
        (hRigid U)) :
    CMHarrisLambdaTowerAdmissibleContinuousStatement D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q p ρ existence geometry hRigid l degree :=
  cmHarrisLambdaTowerAdmissibleContinuous_of_levels D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
    q p ρ existence geometry hRigid l degree hN
    (fun hdiv U => cmHarrisLambdaCohomologyFiniteDimensional_of_statements D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q U ρ p existence geometry (hRigid U) l degree (hAFG hdiv U) (hfin hdiv U))
    (fun hdiv U => cmHarrisLambdaCohomologyContinuous_of_statements D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q U ρ p existence geometry (hRigid U) l degree (hAFG hdiv U) (hfin hdiv U) (hsm hdiv U))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
