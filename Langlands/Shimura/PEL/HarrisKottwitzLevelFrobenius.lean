import Langlands.Shimura.PEL.HarrisKottwitzLevelSpecialization
import Langlands.Shimura.PEL.HarrisKottwitzSpecialFrobeniusCohomology

/-! # Geometric Frobenius on the Harris CM torsion stages -/

noncomputable section

universe u wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisKottwitz

open IsDedekindDomain Langlands.Cohomology Langlands.Geometry
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
  {R : Type u} [CommRing R] (G : ModuleSheaf X R)
  [HasDerivedCategory.{wS} (ModuleSheaf (placeGeometricSpecialFibre v f) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- The pullback operator of the closed-fibre Frobenius power with its
canonical comparison on coefficients restricted from the model. -/
def placeGeometricSpecialFrobeniusOperator (degree a : ℕ) :
    let H := (cohomology (placeGeometricSpecialFibre v f) R degree).obj
      ((inverseImage (placeGeometricSpecialProjection v f) R).obj G)
    H ⟶ H :=
  cohomologyPullbackWithCoefficients (placeGeometricSpecialFrobenius v f a) R degree
    (placeGeometricSpecialFrobeniusCoefficientIso v f G a).hom

end Langlands.Shimura.PEL.HarrisKottwitz

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Shimura.PEL.HarrisKottwitz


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
  (U : SmallCMLevel D)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U

variable (v : Global.FinitePlace F) {𝒳 : Scheme.{0}}
  (f : 𝒳 ⟶ Spec (.of (CMIntegralTraitRing v))) (j : (levelOver).left ⟶ 𝒳)
  (hj : IsPullback j (levelOver).hom f (cmIntegralTraitGenericMap v))

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (r : ℕᵒᵖ)

local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "system" => cmHarrisCoefficientSystem D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry hRigid
local notation "galoisAction" => cmHarrisGeometricGaloisCohomologyAction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm
  existence geometry hRigid

variable (𝓜 : ModuleSheaf 𝒳 Rcoeff) (e : (inverseImage j Rcoeff).obj 𝓜 ≅ (system).obj r)

variable [HasDerivedCategory.{wS} (ModuleSheaf Xbar Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

variable [Smooth f] [IsProper f] {N : ℕ}
  (hNv : (N : 𝓞 F) ∉ v.asIdeal)
  (h𝓜 : IsFiniteLocallyConstantEtaleSheaf 𝓜) (hN : N • 𝟙 𝓜 = 0)
  (degree : ℕ)

local notation "eHarris" => cmHarrisLevelSpecializationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U v f j hj ρ ℓ existence geometry
  hRigid r 𝓜 e hNv h𝓜 hN degree

local notation "σlocal" x:max => localRestriction v
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) v)) x

/-- The power of global geometric Frobenius obtained from the place acts on the
Harris torsion stage by the corresponding closed-fibre Frobenius pullback under
smooth proper specialization. -/
theorem cmHarrisLevelSpecializationIso_geometricFrobenius (a : ℕ) :
    ((((galoisAction) degree).obj r).ρ (σlocal (geometricFrobeniusLift v) ^ a)).asHom ≫
        (eHarris).hom =
      (eHarris).hom ≫ placeGeometricSpecialFrobeniusOperator v f 𝓜 degree a := by
  rw [← map_pow]
  rw [cmHarrisLevelSpecializationIso_equivariant,
    modelCohomologyPullback_geometricFrobenius, placeGeometricSpecialFrobeniusOperator]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
