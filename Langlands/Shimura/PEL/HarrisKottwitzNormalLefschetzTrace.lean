import Langlands.Shimura.PEL.HarrisKottwitzPlaceLefschetzOperator
import Langlands.Shimura.PEL.HarrisKottwitzNormalTraceLimit
import Langlands.Shimura.PEL.HarrisKottwitzModelReverseDiagram
import Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement

/-! # The λ-adic Lefschetz operator for a normal Harris refinement -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain IsLocalRing _root_.Algebra Langlands.AbelianScheme
open HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open EtaleTorsorTrace EtaleFrobeniusCorrespondenceLefschetz EtaleCorrespondenceCoefficientRefinement
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.SmallLevelGaloisTower

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private theorem baseChange_normalized_composite {R H : Type} [CommRing R] [Field H]
    [CharZero H] [Algebra R H] {X Y : ℕᵒᵖ ⥤ ModuleCat.{0} R}
    (F G : X ⟶ X) (P : X ⟶ Y) (T : Y ⟶ X) {a b d : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (h : (a * d) • G = F ≫ P ≫ T) :
    (limMap G).hom.baseChange H = (a * b) •
      ((((a * (a * d) : ℕ) : H)⁻¹ • (limMap T).hom.baseChange H).comp
        (((b : H)⁻¹ • (limMap P).hom.baseChange H).comp ((limMap F).hom.baseChange H))) := by
  have hlim : limMap ((a * d) • G) = (a * d) • limMap G := by
    apply limit.hom_ext
    intro k
    simp only [limMap_π, NatTrans.app_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  have hbase := congrArg (fun t : X ⟶ X => (limMap t).hom.baseChange H) h
  rw [hlim, ModuleCat.hom_nsmul,
    ← LinearMap.baseChangeHom_apply, _root_.map_nsmul, LinearMap.baseChangeHom_apply,
    ← Nat.cast_smul_eq_nsmul H] at hbase
  change (((a * d : ℕ) : H) • (limMap G).hom.baseChange H) =
    (lim.map (F ≫ P ≫ T)).hom.baseChange H at hbase
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.baseChange_comp] at hbase
  have haH : (a : H) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbH : (b : H) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hdH : (d : H) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have had : ((a * d : ℕ) : H) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero haH hdH
  have hw : ((a * b : ℕ) : H) * ((b : H)⁻¹ * ((a * (a * d) : ℕ) : H)⁻¹) =
      ((a * d : ℕ) : H)⁻¹ := by
    push_cast
    field_simp [haH, hbH, hdH]
  simp only [← Nat.cast_smul_eq_nsmul H, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_smul, hw, ← LinearMap.comp_assoc]
  change (((a * d : ℕ) : H) • (limMap G).hom.baseChange H) =
    (((limMap T).hom.baseChange H).comp ((limMap P).hom.baseChange H)).comp
      ((limMap F).hom.baseChange H) at hbase
  rw [← hbase, inv_smul_smul₀ had]

private theorem trace_composite_eq_of_intertwines {H X Y X' Y' : Type} [Field H]
    [AddCommGroup X] [Module H X] [AddCommGroup Y] [Module H Y]
    [AddCommGroup X'] [Module H X'] [AddCommGroup Y'] [Module H Y']
    (eX : X ≃ₗ[H] X') (eY : Y ≃ₗ[H] Y')
    (F : X →ₗ[H] X) (P : X →ₗ[H] Y) (T : Y →ₗ[H] X)
    (F' : X' →ₗ[H] X') (P' : X' →ₗ[H] Y') (T' : Y' →ₗ[H] X')
    (hF : eX.toLinearMap.comp F = F'.comp eX.toLinearMap)
    (hP : eY.toLinearMap.comp P = P'.comp eX.toLinearMap)
    (hT : eX.toLinearMap.comp T = T'.comp eY.toLinearMap) :
    LinearMap.trace H X (T.comp (P.comp F)) =
      LinearMap.trace H X' (T'.comp (P'.comp F')) := by
  have hconj : eX.conj (T.comp (P.comp F)) = T'.comp (P'.comp F') := by
    apply LinearMap.ext
    intro x
    change eX (T (P (F (eX.symm x)))) = T' (P' (F' x))
    have hF' y : eX (F y) = F' (eX y) := DFunLike.congr_fun hF y
    have hP' y : eY (P y) = P' (eX y) := DFunLike.congr_fun hP y
    have hT' y : eX (T y) = T' (eY y) := DFunLike.congr_fun hT y
    rw [hT', hP', hF', eX.apply_symm_apply]
  rw [← hconj, LinearMap.trace_conj']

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (v : Global.FinitePlace F) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" U:max => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "systemAt" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry
  (hRigid U)
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] [Fintype (SmallCMResidualGroup D U V)]
  (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e)
  (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
  (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
  (Ψ : MV.model.left ⟶ MU.model.left) [Etale Ψ] [IsFinite Ψ]
  (hΨ : Ψ ≫ MU.model.hom = MV.model.hom)
  (hΨg : MV.genericInclusion ≫ Ψ =
    (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)
  (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
  (hφ : ∀ γ, φ γ ≫ Ψ = Ψ)
  (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
    (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion)
  {s t : ℕ} (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ) ⟶ ⟨U, t⟩)
  (Φ : MV.model.left ⟶ MU.model.left)
  (hΦ : Φ ≫ MU.model.hom = MV.model.hom)
  (hΦg : MV.genericInclusion ≫ Φ = (schemes).map f.hom ≫ MU.genericInclusion)

attribute [local instance] CMHarrisCoefficientModel.smooth

local notation "modelTorsor" => cmHarrisModelNormalTorsor D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
  hRigid U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ
local notation "modelTorsorFinite" => cmHarrisModelNormalTorsor_isFiniteGeometricTorsor D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence
  geometry hRigid U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ
local notation "specialTorsor" => placeSpecialAction v MU.model.hom modelTorsor MV.model.hom hΨ
local notation "specialTorsorFinite" => placeSpecialAction_isFiniteGeometricTorsor v MU.model.hom
  modelTorsor MV.model.hom hΨ modelTorsorFinite
local notation "forward" => cmHarrisModelTransporterCoefficientNatTrans D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  f MV MU Φ hΦg
local notation "weightedReverse" => cmHarrisModelWeightedReverseNatTrans D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V hVU e he MU MV Ψ hΨg
local notation "a" => m ^ e
local notation "b" => m ^ (t - s)
local notation "d" => Fintype.card (SmallCMResidualGroup D U V)

/-- The closed-fibre coefficient map uses the scaled transporter pullback
and the weighted reverse coefficient map of the normal cover. -/
def cmHarrisNormalLefschetzCoefficient :=
  placeClosedCorrespondenceCoefficient v MU.model.hom modelTorsor MV.model.hom hΨ
    Φ hΦ forward weightedReverse

variable [geomDerived : ∀ U : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

variable (i j : ℕ)

local notation "pr" => placeGeometricSpecialProjection v MU.model.hom
local notation "prC" => placeGeometricSpecialProjection v MV.model.hom
local notation "residuePasted" => placeGeometricSpecialMap_over v MU.model.hom
  (geometricFrobeniusLift v ^ j)
local notation "pasted₁" => placeGeometricSpecialFibreMap_over v MU.model.hom MV.model.hom Ψ hΨ
local notation "pasted₂" => placeGeometricSpecialFibreMap_over v MU.model.hom MV.model.hom Φ hΦ
local notation "Gdirect" => globalOperator specialTorsor specialTorsorFinite i
  (projectionCoefficient MU.coefficients residuePasted)
  (correspondenceCoefficient pasted₁ pasted₂ (forward ≫ weightedReverse))
local notation "specialFrobenius" =>
  placeGeometricSpecialFrobeniusNatTrans v MU.model.hom MU.coefficients i j
local notation "specialPullback" => cmHarrisSpecialTransporterNatTrans D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  f MV MU i
local notation "specialTrace" => cmHarrisSpecialNormalModelTraceNatTrans D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ i
local notation "reverseAt" k:max => cmHarrisModelReverseMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V hVU e he k MU MV Ψ hΨg
local notation "traceAt" k:max => cmHarrisSpecialNormalModelStageTrace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ i k

private theorem normalLefschetzOperator_weighted :
    (a * d) • Gdirect = specialFrobenius ≫ specialPullback ≫ specialTrace := by
  refine NatTrans.ext (funext fun k => ?_)
  have hPull := cmHarrisSpecialTransporterNatTrans_app D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
    f MV MU Φ hΦg i hΦ k
  have hRev : (weightedReverse).app k = a • reverseAt k := rfl
  have hTrace : (specialTrace).app k = (a * (a * d)) • traceAt k := rfl
  simp only [NatTrans.app_nsmul, NatTrans.comp_app]
  rw [placeModelCorrespondence_globalOperator_app v MU.model.hom modelTorsor
    modelTorsorFinite MV.model.hom hΨ Φ hΦ forward weightedReverse i j k, hPull, hTrace, hRev,
    cmHarrisModelTransporterCoefficientNatTrans_app]
  simp only [cmHarrisSpecialStageMap, cmHarrisSpecialNormalModelStageTrace,
    cmHarrisSpecialNormalStageTrace, cmHarrisSpecialNormalTorsor, squareReverse, stageTrace,
    Functor.map_nsmul,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, ← mul_smul, Nat.mul_comm (a * d) a]

variable (lam : FinitePlacesAbove K ℓ)

attribute [local instance] harrisCoefficientComponentAlgebra

local notation "Λ" => FiniteCompletion K lam.1
local notation "modelCoeff" => cmHarrisNormalLefschetzCoefficient D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
  hRigid U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ f Φ hΦ hΦg
local notation "hg₁" => placeGeometricSpecialFibreMap_closed v MU.model.hom MV.model.hom Ψ hΨ
local notation "hg₂" => placeGeometricSpecialFibreMap_closed v MU.model.hom MV.model.hom Φ hΦ
local notation "prClose" => placeGeometricSpecialToClosedFibre v MU.model.hom
local notation "fibreProjection" => pullback.fst MU.model.hom
  (Spec.map (CommRingCat.ofHom (residue (HeightOneSpectrum.valuationSubringAtPrime F v))))
local notation "closedDiagram" => MU.coefficients ⋙ inverseImage fibreProjection Rcoeff
local notation "Gclosed" => globalOperator specialTorsor specialTorsorFinite i
  (projectionCoefficient closedDiagram
    (placeGeometricSpecialMap_closed v MU.model.hom (geometricFrobeniusLift v ^ j)))
  (correspondenceCoefficient hg₁ hg₂ modelCoeff)
local notation "specialPullλ" => cmHarrisSpecialTransporterLambdaPullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
  hRigid f MV MU i lam
local notation "specialTraceλ" => cmHarrisSpecialNormalModelLambdaTrace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
  hRigid U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ i lam
local notation "specialFrobλ" => (limMap specialFrobenius).hom.baseChange Λ
local notation "Hlev" => cmHarrisLambdaLevelCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i
local notation "genericCoh" U:max => cmHarrisLambdaCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ existence geometry
  (hRigid U) lam i
local notation "genericFrob" => ((genericCoh U).ρ ((localRestriction v
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) v)) (geometricFrobeniusLift v)) ^ j)).asHom.hom
local notation "genericPull" => ((Hlev).map f.hom.op).hom.hom
local notation "genericTrace" => cmHarrisLambdaNormalTrace D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i U V hVU e he
local notation "eLambda" U:max M:max => cmHarrisLambdaSpecializationIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence geometry
  (hRigid U) M i lam

omit geomDerived in
private theorem normalLefschetz_closed_trace :
    lambdaTrace Λ Gclosed = lambdaTrace Λ Gdirect := by
  let eSh := Functor.associator MU.coefficients (inverseImage fibreProjection Rcoeff)
      (inverseImage prClose Rcoeff) ≪≫
    Functor.isoWhiskerLeft MU.coefficients
      (projectionInverseImageIso Rcoeff fibreProjection pr prClose
        (placeGeometricSpecialToClosedFibre_fst v MU.model.hom))
  exact trace_baseChange_limMap_eq_of_intertwines Λ
    (Functor.isoWhiskerRight eSh (cohomology (placeGeometricSpecialFibre v MU.model.hom) Rcoeff i))
    Gclosed Gdirect (placeClosedCorrespondence_globalOperator v MU.model.hom modelTorsor
      modelTorsorFinite MV.model.hom hΨ Φ hΦ forward weightedReverse i j)

private theorem normalLefschetz_direct_baseChange :
    (limMap Gdirect).hom.baseChange Λ =
      (a * b) • (specialTraceλ).comp ((specialPullλ).comp specialFrobλ) := by
  let : CharZero Λ := charZero_of_injective_algebraMap (algebraMap K Λ).injective
  have hweighted := normalLefschetzOperator_weighted D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
    hRigid U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ f Φ hΦ hΦg i j
  unfold cmHarrisSpecialNormalModelLambdaTrace cmHarrisSpecialTransporterLambdaPullback
  rw [← Nat.cast_pow]
  exact baseChange_normalized_composite (H := Λ) specialFrobenius Gdirect
    specialPullback specialTrace (pow_ne_zero _ hm) (pow_ne_zero _ hm)
    Fintype.card_ne_zero hweighted

private theorem normalLefschetz_trace_specialization :
    LinearMap.trace Λ _ ((specialTraceλ).comp ((specialPullλ).comp specialFrobλ)) =
      LinearMap.trace Λ _ ((genericTrace).comp ((genericPull).comp genericFrob)) := by
  have hF := cmHarrisLambdaSpecializationIso_geometricFrobenius D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence geometry
    (hRigid U) MU i lam j
  have hP := cmHarrisLambdaTransporter_specialization D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
    hRigid f MV MU i lam
  have hT := cmHarrisNormalModelLambdaTrace_specialization D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
    hRigid U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ i lam
  exact (trace_composite_eq_of_intertwines (eLambda U MU).toLinearEquiv
    (eLambda V MV).toLinearEquiv genericFrob genericPull genericTrace
    specialFrobλ specialPullλ specialTraceλ hF hP hT).symm

/-- The closed-fibre Lefschetz operator for the normal refinement has the
trace of the generic Frobenius, transporter and normal trace, multiplied
by the two scaling factors from the coefficient maps. -/
theorem cmHarrisNormalLefschetz_trace :
    lambdaTrace Λ Gclosed = (a * b) •
      LinearMap.trace Λ _ ((genericTrace).comp ((genericPull).comp genericFrob)) := by
  rw [normalLefschetz_closed_trace, lambdaTrace, normalLefschetz_direct_baseChange,
    _root_.map_nsmul]
  exact congrArg (fun x : Λ => (a * b) • x)
    (normalLefschetz_trace_specialization D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU
      e he MU MV Ψ hΨ hΨg φ hφ hjφ f i j lam)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
