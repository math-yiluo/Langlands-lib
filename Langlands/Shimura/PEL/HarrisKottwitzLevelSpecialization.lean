import Langlands.Shimura.PEL.HarrisKottwitzSpecializationActions
import Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionModels
import Langlands.Geometry.EtaleCoefficientDiagramPullback

/-!
# Specialization of the Harris CM Galois action at a torsion stage
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Shimura.PEL.HarrisKottwitz

private theorem harrisModelTorsion_ne_zero {F : Type} [Field F] [NumberField F]
    (v : Global.FinitePlace F) {N : ℕ} (hNv : (N : 𝓞 F) ∉ v.asIdeal) : N ≠ 0 := by
  rintro rfl
  exact hNv (by simp)

private theorem harrisModelTorsion_isUnit {F : Type} [Field F] [NumberField F]
    (v : Global.FinitePlace F) {N : ℕ} (hNv : (N : 𝓞 F) ∉ v.asIdeal) :
    IsUnit (N : CMIntegralTraitRing v) := by
  have hunit := IsLocalization.map_units (CMIntegralTraitRing v)
    (⟨(N : 𝓞 F), hNv⟩ : v.asIdeal.primeCompl)
  simpa only [map_natCast] using hunit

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
local notation "geometricOver" => (cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U
local notation "Xbar" => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U
local notation "π" => (cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).app U
local notation "gal" σ:max => (cmGeometricGaloisMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q σ).app U
local notation "gal_over" σ:max => cmGeometricGaloisMap_app_projection D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q σ U

variable (v : Global.FinitePlace F) {𝒳 : Scheme.{0}}
  (f : 𝒳 ⟶ Spec (.of (CMIntegralTraitRing v))) (j : (levelOver).left ⟶ 𝒳)
  (hj : IsPullback j (levelOver).hom f (cmIntegralTraitGenericMap v))

include hj in
private theorem harrisPlaceGeometricPullback :
    IsPullback (π ≫ j) (geometricOver).hom f (placeGeometricGenericPoint v) := by
  have hbase : cmGeometricFieldMap (F := F) ≫ cmIntegralTraitGenericMap v =
      placeGeometricGenericPoint v := by
    change Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (CMIntegralTraitRing v) F)) =
      Spec.map (CommRingCat.ofHom
        ((algebraMap F (AlgebraicClosure F)).comp (algebraMap (CMIntegralTraitRing v) F)))
    rw [← Spec.map_comp]
    rfl
  rw [← hbase]
  exact (cmGeometricSchemeTower_isPullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U).paste_horiz hj

local notation "sq" => harrisPlaceGeometricPullback D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U v f j hj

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
local notation "geometricSystem" => cmHarrisGeometricCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm
  existence geometry hRigid
local notation "coefficientIso" => cmHarrisGeometricCoefficientGaloisIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm
  existence geometry hRigid
local notation "galoisAction" => cmHarrisGeometricGaloisCohomologyAction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm
  existence geometry hRigid

variable (𝓜 : ModuleSheaf 𝒳 Rcoeff) (e : (inverseImage j Rcoeff).obj 𝓜 ≅ (system).obj r)

private def harrisSpecializationCoefficientsIso :
    (geometricSystem).obj r ≅ (inverseImage (π ≫ j) Rcoeff).obj 𝓜 :=
  ((inverseImage π Rcoeff).mapIso e).symm ≪≫
    (projectionInverseImageIso Rcoeff j (π ≫ j) π rfl).app 𝓜

local notation "eCoeff" => harrisSpecializationCoefficientsIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U j ρ ℓ existence
  geometry hRigid r 𝓜 e

variable [HasDerivedCategory.{wS} (ModuleSheaf Xbar Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

variable [Smooth f] [IsProper f] {N : ℕ}
  (hNv : (N : 𝓞 F) ∉ v.asIdeal)
  (h𝓜 : IsFiniteLocallyConstantEtaleSheaf 𝓜) (hN : N • 𝟙 𝓜 = 0)
  (degree : ℕ)

local notation "cSpec" =>
  placeGeometricSpecialProjection v f
local notation "sCoh" => cohomology (placeGeometricSpecialFibre v f) Rcoeff degree
local notation "gCoh" => cohomology Xbar Rcoeff degree
local notation "ePlace" => placeGeometricSpecializationIso v f sq 𝓜
  (harrisModelTorsion_ne_zero v hNv) (harrisModelTorsion_isUnit v hNv) h𝓜 hN degree

/-- Identify an actual Harris geometric cohomology stage with the cohomology of its
smooth proper model's geometric special fibre, using the supplied coefficient extension. -/
def cmHarrisLevelSpecializationIso :
    (gCoh).obj ((geometricSystem).obj r) ≅
      (sCoh).obj ((inverseImage cSpec Rcoeff).obj 𝓜) :=
  (gCoh).mapIso eCoeff ≪≫ ePlace

local notation "eHarris" => cmHarrisLevelSpecializationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U v f j hj ρ ℓ existence geometry
  hRigid r 𝓜 e hNv h𝓜 hN degree

local notation "σlocal" x:max => localRestriction v
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) v)) x

/-- The Harris torsion-stage Galois operator commutes with specialization to the
cohomology pullback induced by the local residue action. -/
theorem cmHarrisLevelSpecializationIso_equivariant (x : LocalGroup v) :
    ((((galoisAction) degree).obj r).ρ (σlocal x)).asHom ≫ (eHarris).hom =
      (eHarris).hom ≫ modelCohomologyPullback 𝓜 degree (placeGeometricSpecialMap v f x)
        (placeGeometricSpecialMap_over v f x) := by
  let σ₀ := σlocal x
  have hproj : gal σ₀ ≫ (π ≫ j) = π ≫ j := by rw [reassoc_of% (gal_over σ₀)]
  have hstruct : gal σ₀ ≫ (geometricOver).hom =
      (geometricOver).hom ≫ cmGeometricGaloisBaseMap σ₀ :=
    cmGeometricGaloisMap_app_structure D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q σ₀ U
  have hPlace := placeGeometricSpecializationIso_equivariant v f sq 𝓜
    (harrisModelTorsion_ne_zero v hNv) (harrisModelTorsion_isUnit v hNv) h𝓜 hN
    degree x (gal σ₀) hproj hstruct
  rw [cmHarrisGeometricGaloisCohomologyAction_obj_ρ,
    cmHarrisGeometricCoefficientGaloisIso_hom_app]
  let Fgal := inverseImage (gal σ₀) Rcoeff
  let α := (projectionInverseImageIso Rcoeff π π (gal σ₀) (gal_over σ₀)).hom
  let β := (projectionInverseImageIso Rcoeff (π ≫ j) (π ≫ j) (gal σ₀) hproj).hom.app 𝓜
  let θ := (projectionInverseImageIso Rcoeff j (π ≫ j) π rfl).app 𝓜
  let ebar := (inverseImage π Rcoeff).mapIso e
  have hn : Fgal.map ebar.hom ≫ α.app ((system).obj r) =
      α.app ((inverseImage j Rcoeff).obj 𝓜) ≫ ebar.hom :=
    α.naturality e.hom
  have hpaste : Fgal.map θ.hom ≫ β = α.app ((inverseImage j Rcoeff).obj 𝓜) ≫ θ.hom :=
    projectionInverseImageIso_paste Rcoeff j (π ≫ j) (π ≫ j) π (gal σ₀) π
      rfl hproj rfl (gal_over σ₀) 𝓜
  have hcoeff : Fgal.map (eCoeff).hom ≫ β = α.app ((system).obj r) ≫ (eCoeff).hom := by
    change Fgal.map (ebar.inv ≫ θ.hom) ≫ β =
      α.app ((system).obj r) ≫ ebar.inv ≫ θ.hom
    rw [← cancel_epi (Fgal.map ebar.hom)]
    calc
      _ = Fgal.map θ.hom ≫ β := by
        rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
      _ = _ := by rw [hpaste, reassoc_of% hn, Iso.hom_inv_id_assoc]
  have hCoh : cohomologyPullbackWithCoefficients (gal σ₀) Rcoeff degree
      (α.app ((system).obj r)) ≫ (gCoh).map (eCoeff).hom =
      (gCoh).map (eCoeff).hom ≫ modelCohomologyPullback 𝓜 degree (gal σ₀) hproj := by
    change cohomologyPullbackWithCoefficients (gal σ₀) Rcoeff degree
        (α.app ((system).obj r)) ≫ (gCoh).map (eCoeff).hom =
      (gCoh).map (eCoeff).hom ≫ cohomologyPullbackWithCoefficients (gal σ₀) Rcoeff degree β
    have hnat := (cohomologyPullback (gal σ₀) Rcoeff degree).naturality (eCoeff).hom
    dsimp only [Functor.comp_map, Functor.comp_obj] at hnat
    simp only [cohomologyPullbackWithCoefficients, Category.assoc,
      ← Functor.map_comp, ← hcoeff]
    rw [Functor.map_comp, reassoc_of% hnat]
    rfl
  change cohomologyPullbackWithCoefficients (gal σ₀) Rcoeff degree
      (α.app ((system).obj r)) ≫ ((gCoh).map (eCoeff).hom ≫ (ePlace).hom) =
    ((gCoh).map (eCoeff).hom ≫ (ePlace).hom) ≫ _
  rw [← Category.assoc, hCoh, Category.assoc, hPlace, Category.assoc]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
