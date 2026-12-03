import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleCohomologyReduction
import Langlands.Cohomology.DivisibleSystem.EtaleAdicFiniteGeneration
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaNormalInvariants
import Langlands.Cohomology.HarrisCMCohomology.FiniteProof
import Langlands.Cohomology.HarrisCMCohomology.GaloisSmoothFiniteLevel
import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.ReductionProof
import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.SectionsProof
import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.InjectiveAcyclicProof

/-!
# Fixed-vector comparison, admissibility and Galois continuity of CM λ-adic tower cohomology

The normal-level invariants theorem gives the fixed-vector comparison.
Finite generation and torsion cohomology finiteness give finite-dimensional
cohomology at each level. Finite-level descent of torsion cohomology classes
gives smoothness for the Galois action on the torsion stages, which yields
continuous Galois orbits on the compact open fixed spaces of the tower.
-/

noncomputable section

universe wS wR

open CategoryTheory AlgebraicGeometry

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

/-- Fixed-vector comparison, admissibility and continuous Galois orbits for the CM λ-adic tower. -/
theorem cmHarrisLambdaTowerAdmissibleContinuous :
    CMHarrisLambdaTowerAdmissibleContinuousStatement D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor
      q p ρ existence geometry hRigid l degree := by
  refine cmHarrisLambdaTowerAdmissibleContinuous_of_cohomologyStatements D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
    l degree
    (cmHarrisLambdaNormalInvariants D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q p ρ existence geometry hRigid l degree)
    (fun _ _ => DivisibleSystem.etaleAdicFiniteGenerationStatement _ _ _)
    (fun _ U => HarrisCMCohomology.harrisCMCohomologyFinite D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U ρ p _ _ existence geometry
      (hRigid U))
    ?_
  intro _ U
  refine HarrisCMCohomology.harrisCMGaloisSmoothFiniteLevelReduction D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ p _ _ existence geometry
    (hRigid U) ?_
  intro k L' _ _ _ Y f R _ _ _ _ _ _
  exact EtaleBaseChangeFiniteLevel.baseChangeCohomologyFiniteLevelReduction (L := L') f R
    (EtaleBaseChangeFiniteLevel.baseChangeSectionsFiniteLevel f R)
    (EtaleBaseChangeFiniteLevel.baseChangeInjectiveAcyclic f R)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
