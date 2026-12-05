import Langlands.Shimura.PEL.HarrisTaylorCMComplexPointBaseChange
import Langlands.Shimura.PEL.HarrisTaylorCMArtinTorsionComparison
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaLevelFiniteContinuous
import Langlands.Shimura.PEL.HarrisCoefficientCochainLimit
import Langlands.Shimura.PEL.HarrisCoefficientFieldLocalization
import Mathlib.Algebra.Category.ModuleCat.Descent
import Langlands.Algebra.ExtendScalarsTensor

/-! # The λ-adic comparison from finite Betti cochains -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry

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

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (U : SmallCMLevel D)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)


open Langlands.Cohomology.DivisibleSystem Langlands.Global AdelicFunctoriality
open scoped TensorProduct

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "Xbar" => ((geometricOver).obj U).left
set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding
set_option hygiene false in
local notation "Xcomplex" => ((complexOver).obj U).left
set_option hygiene false in
local notation "classicalLevel" => ArtinComparison.complexPoints ((complexOver).obj U)
set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "ℓ" => harrisCoefficientPrime p
set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
  existence geometry hRigid
set_option hygiene false in
local notation "kLam" l:max => FiniteCompletion K (l).1
set_option hygiene false in
local notation "extendR" l:max => ModuleCat.extendScalars (harrisCoefficientComponentMap K p l)
set_option hygiene false in
local notation "extendK" l:max => ModuleCat.extendScalars (algebraMap K (kLam l))

/-- The finite integral and rational cochain comparisons on the actual complex space.
The reduction comparison is a diagram isomorphism, and the two cochain models after
extension to the coefficient field are compared before taking homology. -/
structure CMHarrisFiniteBettiCochains where
  integral : CochainComplex (ModuleCat.{0} R) ℕ
  rational : CochainComplex (ModuleCat.{0} K) ℕ
  finite_integral : ∀ i, Module.Finite R (integral.X i)
  reductions (i : ℕ) :
    reductionTower ℓ integral ⋙ HomologicalComplex.homologyFunctor _ _ i ≅
      topSystem ⋙ TopologicalDerivedSections.ordinaryCohomology classicalLevel R i
  betti (i : ℕ) : rational.homology i ≅
    ModuleCat.of K (u.index → cmHarrisBettiCohomology D C ρ U i)
  scalars (l : FinitePlacesAbove K p) :
    ((extendR l).mapHomologicalComplex (ComplexShape.up ℕ)).obj integral ≅
      ((extendK l).mapHomologicalComplex (ComplexShape.up ℕ)).obj rational

variable [HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

set_option hygiene false in
local notation "ellAdic(" i ")" => cmHarrisEllAdicCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
  hRigid i
set_option hygiene false in
local notation "lambdaAdic(" l "," i ")" => cmHarrisLambdaCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
  hRigid l i

/-- Proper base change and Artin comparison identify the torsion-limit module with the
homology of the integral Betti model. -/
def cmHarrisEllAdicFiniteBettiIso
    (artin : ArtinComparison.ArtinCohomologyComparisonStatement)
    (P : CMHarrisFiniteBettiCochains D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ p U existence geometry hRigid u)
    (i : ℕ) : (ellAdic(i)).V ≅ P.integral.homology i := by
  letI : HasDerivedCategory.{wS} (EtaleDerivedSections.ModuleSheaf Xbar R) :=
    ‹HasDerivedCategory.{wS} (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C
      preservation composition unitCoherence associativity comparison symmetry stability square
      universality dualityNaturality polarizationStability compatibility h htor q).obj U) R)›
  letI := HasDerivedCategory.standard (EtaleDerivedSections.ModuleSheaf Xcomplex R)
  let e := cmHarrisGeometricToTopologicalTorsionCohomologyIso D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q u.embedding U ρ p existence geometry hRigid
    artin i
  exact cmHarrisEllAdicVIso D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q U ρ p existence geometry hRigid i ≪≫
    HasLimit.isoOfNatIso (e ≪≫ (P.reductions i).symm) ≪≫
    harrisCoefficientCochainReductionLimitIso K p P.integral P.finite_integral i

/-- The fixed-level λ-adic comparison given the Artin theorem and the finite Betti models. -/
def cmHarrisLambdaBettiOfFiniteCochains
    (artin : ArtinComparison.ArtinCohomologyComparisonStatement)
    (P : CMHarrisFiniteBettiCochains D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ p U existence geometry hRigid u)
    (l : FinitePlacesAbove K p) (i : ℕ) :
    (lambdaAdic(l,i)).V ≃ₗ[kLam l]
      kLam l ⊗[K] (u.index → cmHarrisBettiCohomology D C ρ U i) := by
  letI := harrisCoefficientComponentAlgebra K p l
  have hflatR : (harrisCoefficientComponentMap K p l).Flat := by
    change (algebraMap R (kLam l)).Flat
    exact RingHom.flat_algebraMap_iff.mpr (harrisCoefficientComponent_flat K p l)
  have hflatK : (algebraMap K (kLam l)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have : PreservesFiniteLimits (extendR l) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflatR
  have : PreservesFiniteLimits (extendK l) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflatK
  let e := cmHarrisEllAdicFiniteBettiIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ p U existence geometry hRigid u artin P i
  let eR := (mapHomologicalComplexHomologyIso (extendR l) (ComplexShape.up ℕ) i).app P.integral
  let eK := (mapHomologicalComplexHomologyIso (extendK l) (ComplexShape.up ℕ) i).app P.rational
  let eH := (HomologicalComplex.homologyFunctor _ _ i).mapIso (P.scalars l)
  let eR' := Langlands.Scheme.Modules.extendScalarsAlgebraEquiv (CommRingCat.of R)
    (CommRingCat.of (kLam l)) (ellAdic(i)).V
  let eK' := Langlands.Scheme.Modules.extendScalarsAlgebraEquiv (CommRingCat.of K)
    (CommRingCat.of (kLam l)) (ModuleCat.of K (u.index → cmHarrisBettiCohomology D C ρ U i))
  exact eR'.symm.trans ((((extendR l).mapIso e ≪≫ eR.symm ≪≫ eH ≪≫ eK ≪≫
    (extendK l).mapIso (P.betti i)).toLinearEquiv).trans eK')

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
