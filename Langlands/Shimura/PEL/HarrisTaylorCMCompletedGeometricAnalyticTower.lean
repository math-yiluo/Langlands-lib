import Langlands.Cohomology.CompletedGaloisSmoothCohomology
import Langlands.Geometry.Analytic.FixedFieldHausdorffEtaleRestriction
import Langlands.Geometry.Analytic.GroundFieldExtensionEtaleProof
import Langlands.Geometry.Analytic.StrongEtaleSmallIndexComparisonProof
import Langlands.Global.CompletionPadic
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCoefficientCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMEllAdicGaloisCohomology

/-! # The completed geometric analytic CM tower with its local absolute Galois action -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

open Langlands.Analytic (CompleteUltrametricField SpaceOverField)
open Langlands.Analytic.SpaceOverField
open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationEquivalence)
open Langlands.Global.CompletionPadic
open Langlands.Shimura.Coefficients Opposite

variable (v : Global.FinitePlace F)

local notation "localField" => Global.FiniteCompletion F v
local notation "prime" => residuePrime v
local notation "galois" => Field.absoluteGaloisGroup localField

/-- The spectral norm of a finite extension of `ℚ_p` is ultrametric. -/
private theorem padicCanonical_ultrametric {ℓ : ℕ} [Fact ℓ.Prime] (P : PadicField.{0} ℓ) :
    @IsUltrametricDist P.Carrier P.canonicalNormedField.toDist := by
  let := P.canonicalNormedField
  let := P.canonicalNormedAlgebra
  exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := Padic ℓ) (L := P.Carrier))

omit [IsTotallyComplex F] [IsCMField F] in
/-- The arithmetic completion equipped with the norm extending the usual `p`-adic norm. -/
abbrev cmCompletionSpectralNorm : NontriviallyNormedField localField :=
  (padicField v).canonicalNormedField

omit [IsTotallyComplex F] [IsCMField F] in
private theorem cmCompletionSpectral_ultrametric :
    @IsUltrametricDist localField (cmCompletionSpectralNorm v).toDist :=
  padicCanonical_ultrametric (padicField v)

omit [IsTotallyComplex F] [IsCMField F] in
private theorem cmCompletionSpectral_complete :
    @CompleteSpace localField (cmCompletionSpectralNorm v).toUniformSpace :=
  (padicField v).canonical_complete_proper.1

omit [IsTotallyComplex F] [IsCMField F] in
/-- The finite-place completion as a complete analytic ground field with spectral norm. -/
abbrev cmCompletionSpectralField : CompleteUltrametricField.{0} :=
  @CompleteUltrametricField.of localField (cmCompletionSpectralNorm v).toNormedField
    (cmCompletionSpectral_ultrametric v) (cmCompletionSpectral_complete v)

local notation "K₀" => cmCompletionSpectralField v

/-- The represented local analytic tower for the finite-place norm extending the `p`-adic norm. -/
abbrev cmCompletionSpectralAnalyticTower :
    SmallCMLevel D ⥤ @LocalizedCategory.{0, 0, 0} localField
      (cmCompletionSpectralNorm v).toNormedField (cmCompletionSpectral_ultrametric v)
      (cmCompletionSpectral_complete v) :=
  letI := cmCompletionSpectralNorm v
  letI := cmCompletionSpectral_ultrametric v
  letI := cmCompletionSpectral_complete v
  cmFieldAnalyticTower D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q localField

local notation "baseTower" => cmCompletionSpectralAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

private abbrev saturationEquivalence (K : CompleteUltrametricField.{0}) :
    K.CompatibleAnalyticCategory.{0, 0} ≌ LocalizedCategory.{0, 0, 0} (K := K) :=
  localizedSaturationEquivalence (K := K)

local notation "Sat" => saturationEquivalence K₀

private theorem compatibleBaseLevel_hausdorff (U : SmallCMLevel D) :
    fixedFieldHausdorffProperty.{0, 0} K₀ ((Sat).inverse.obj ((baseTower).obj U)) :=
  hausdorffCompatibleProperty_saturationInverse K₀ ((baseTower).obj U)
    (@cmFieldAnalyticLevel_t2Space E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C
      preservation composition unitCoherence associativity comparison symmetry stability square
      universality dualityNaturality polarizationStability compatibility h htor q
      localField (cmCompletionSpectralNorm v) (cmCompletionSpectral_ultrametric v)
      (cmCompletionSpectral_complete v) _ U)

/-- The represented local levels in the compatible Hausdorff analytic category. -/
def cmCompletionSpectralHausdorffTower :
    SmallCMLevel D ⥤ (fixedFieldHausdorffProperty.{0, 0} K₀).FullSubcategory :=
  ObjectProperty.lift _ (baseTower ⋙ (Sat).inverse)
    (compatibleBaseLevel_hausdorff D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v)

local notation "hausdorffTower" => cmCompletionSpectralHausdorffTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

omit [IsTotallyComplex F] [IsCMField F] in
private abbrev completedExtension :
    (fixedFieldHausdorffProperty.{0, 0} K₀).FullSubcategory ⥤ SemilinearGSpace.{0, 0} galois :=
  letI : NormedField localField := (cmCompletionSpectralNorm v).toNormedField
  letI := (padicField v).canonicalNormedAlgebra
  letI := padicFinite v
  letI := cmCompletionSpectral_ultrametric v
  letI := cmCompletionSpectral_complete v
  completedGaloisSemilinearExtension.{0, 0} prime localField

/-- Scalar extension of the represented local tower to the completed algebraic closure, with
its continuous semilinear action of the local absolute Galois group. -/
def cmCompletedGeometricAnalyticTower : SmallCMLevel D ⥤ SemilinearGSpace.{0, 0} galois :=
  hausdorffTower ⋙ completedExtension v

variable (U : SmallCMLevel D)
  [refinements : (semilinearCompactLiftSystem
    ((cmCompletedGeometricAnalyticTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v).obj U).obj.ρAut).HasFiniteEquivariantRefinements
    (varyingFieldTwistedQuasiEtaleTopology
      ((cmCompletedGeometricAnalyticTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v).obj U).obj.ρAut)]
include refinements

/-- Derived smooth global cohomology after completed geometric scalar extension of an étale
sheaf on a represented local level, with its local absolute Galois action. -/
def cmCompletedGeometricSmoothCohomology (R : Type) [CommRing R] (d : ℕ) :
    Sheaf (@etaleTopology localField (cmCompletionSpectralNorm v).toNormedField
      (cmCompletionSpectral_ultrametric v) (cmCompletionSpectral_complete v) ((baseTower).obj U))
      (ModuleCat.{1} (ULift.{1, 0} R)) ⥤ SmoothRep.{1, 0, 1} (ULift.{1, 0} R) galois :=
  letI : NormedField localField := (cmCompletionSpectralNorm v).toNormedField
  letI := (padicField v).canonicalNormedAlgebra
  letI := padicFinite v
  letI := cmCompletionSpectral_ultrametric v
  letI := cmCompletionSpectral_complete v
  saturationInverseEtaleRestriction (K := K₀) ((baseTower).obj U)
      (compatibleBaseLevel_hausdorff D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v U) (ModuleCat.{1} (ULift.{1, 0} R)) ⋙
    completedGaloisSmoothCohomology.{0, 0, 0} prime localField (groundFieldExtensionEtale.{0, 0, 0})
      ((hausdorffTower).obj U) (ULift.{1, 0} R) (refinements := refinements) d

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- Completed geometric smooth cohomology on the whole system of Harris torsion coefficients. -/
def cmCompletedGeometricHarrisSmoothCohomology (d : ℕ) :
    ℕᵒᵖ ⥤ SmoothRep.{1, 0, 1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)) galois :=
  letI := cmCompletionSpectralNorm v
  letI := cmCompletionSpectral_ultrametric v
  letI := cmCompletionSpectral_complete v
  cmFieldHarrisAnalyticLiftedCoefficientSystem D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q localField U strongEtaleSmallIndexComparison
      ρ p (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) existence geometry hRigid ⋙
    cmCompletedGeometricSmoothCohomology D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v U (refinements := refinements) (HarrisCoefficientIntegers K p) d

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
