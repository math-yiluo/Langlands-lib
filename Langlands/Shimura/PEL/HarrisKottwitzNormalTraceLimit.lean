import Langlands.Shimura.PEL.HarrisKottwitzNormalModelSpecialization
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaNormalTrace

/-! # Specialization of the λ-adic trace of a normal inclusion -/

noncomputable section

universe wS wR

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.CategoryTheory.StagewiseTrace
open Langlands.Shimura.SmallLevelGaloisTower Langlands.Shimura.LevelHecke

section LimitComparison

variable {J B : Type*} [Category J] [Category B]
  {P Q P' Q' : J ⥤ B} (eP : P ≅ P') (eQ : Q ≅ Q') (T : Q ⟶ P)

private def specialTraceOfComponents (S : ∀ k, Q'.obj k ⟶ P'.obj k)
    (comm : ∀ k, T.app k ≫ eP.hom.app k = eQ.hom.app k ≫ S k) : Q' ⟶ P' where
  app := S
  naturality {k k'} κ := by
    let T' := eQ.inv ≫ T ≫ eP.hom
    have happ (r : J) : T'.app r = S r := by
      simp only [T', NatTrans.comp_app, comm, Iso.inv_hom_id_app_assoc]
    rw [← happ k, ← happ k', T'.naturality κ]

variable [HasLimitsOfShape J B] {A₀ B₀ : B}

private theorem transportedLimitTrace_comm (iP : A₀ ≅ limit P) (iQ : B₀ ≅ limit Q)
    (S : Q' ⟶ P') (comm : ∀ k, T.app k ≫ eP.hom.app k = eQ.hom.app k ≫ S.app k) :
    (iQ.hom ≫ lim.map T ≫ iP.inv) ≫ (iP ≪≫ lim.mapIso eP).hom =
      (iQ ≪≫ lim.mapIso eQ).hom ≫ lim.map S := by
  have hNat : T ≫ eP.hom = eQ.hom ≫ S := NatTrans.ext (funext comm)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, hNat]

end LimitComparison

private theorem normalizedBaseChangeTrace_comm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {P Q P' Q' : ModuleCat.{0} R}
    {t : Q ⟶ P} {t' : Q' ⟶ P'} {iP : P ⟶ P'} {iQ : Q ⟶ Q'}
    (weight : S) (comm : t ≫ iP = iQ ≫ t') :
    (iP.hom.baseChange S).comp (weight • t.hom.baseChange S) =
      (weight • t'.hom.baseChange S).comp (iQ.hom.baseChange S) := by
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, ← LinearMap.baseChange_comp]
  exact congrArg (fun f : Q ⟶ P' => weight • f.hom.baseChange S) comm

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

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" U:max => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U

variable (v : Global.FinitePlace F)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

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
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  [Fintype (SmallCMResidualGroup D U V)] (e : ℕ)
  (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e)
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

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

local notation "eStage" U:max M:max degree:max => cmHarrisCohomologySpecializationNatIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence
  geometry (hRigid U) M degree


variable (degree : ℕ)

local notation "coverDegree" => Fintype.card (SmallCMResidualGroup D U V)
local notation "a" => m ^ e
local notation "traceWeight" => a * (a * coverDegree)

local notation "Hs" M:max => (M).coefficients ⋙
  inverseImage (placeGeometricSpecialProjection v (M).model.hom) Rcoeff ⋙
  cohomology (placeGeometricSpecialFibre v (M).model.hom) Rcoeff degree

local notation "stageConj" => cmHarrisScaledStageConj D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
local notation "res" => stageConj degree (cmScaledInclusion D ρ ℓ hVU e e he)
local notation "deck" => fun g : SmallCMResidualGroup D U V =>
  stageConj degree (X := ⟨V, 0⟩) (Y := ⟨V, e⟩)
    (cmScaledNormalInverseArrow D ρ ℓ U V hVU e he g.out)
local notation "geomTrace" => cmHarrisNormalStageTrace D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid U V hVU e he degree
local notation "geomResTrace" => cmHarrisScaledStageConj_inclusion_comp_trace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  U V hVU e he degree
local notation "geomTraceRes" => cmHarrisNormalStageTrace_comp_inclusion D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  U V hVU e he degree
local notation "genericTrace" =>
  actionNatTrans res (deck) geomTrace a (a * coverDegree) geomResTrace geomTraceRes
local notation "specialStage" => cmHarrisSpecialNormalModelStageTrace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ degree

private theorem normalModelTrace_stage_comm (k : ℕᵒᵖ) :
    (genericTrace).app k ≫ (eStage U MU degree).hom.app k =
      (eStage V MV degree).hom.app k ≫ (traceWeight • specialStage k) := by
  rw [actionNatTrans_app, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  simpa only [← Nat.mul_assoc, mul_smul] using
    congrArg (fun t => a • (a • t))
      (cmHarrisNormalModelStageTrace_specialization D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU
        e he MU MV Ψ hΨ hΨg φ hφ hjφ degree k)

/-- The special-fibre stage traces form a natural transformation after weighting by
`ℓ^(2e) * |U/V|`, the multiplier used to form the generic trace on the inverse limit. -/
def cmHarrisSpecialNormalModelTraceNatTrans : Hs MV ⟶ Hs MU := by
  let T := genericTrace
  exact specialTraceOfComponents (eStage U MU degree) (eStage V MV degree) T
    (fun k => traceWeight • specialStage k)
    (normalModelTrace_stage_comm D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he MU MV Ψ hΨ hΨg
        φ hφ hjφ degree)

local notation "specialTrace" => cmHarrisSpecialNormalModelTraceNatTrans D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ degree
local notation "eEll" U:max M:max => cmHarrisEllAdicSpecializationIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence geometry
  (hRigid U) M degree
local notation "genericLimitTrace" =>
  limitTrace res (deck) geomTrace a (a * coverDegree) geomResTrace geomTraceRes
local notation "eForget" U:max =>
  preservesLimitIso (Action.forget (ModuleCat.{0} Rcoeff) (Field.absoluteGaloisGroup F))
    (cmHarrisGeometricGaloisCohomologyAction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry (hRigid U)
      degree)

private theorem normalModelTrace_limit_comm :
    genericLimitTrace ≫ (eEll U MU).hom = (eEll V MV).hom ≫ lim.map specialTrace := by
  let T := genericTrace
  exact transportedLimitTrace_comm (eStage U MU degree) (eStage V MV degree) T
    (eForget U) (eForget V) specialTrace
    (normalModelTrace_stage_comm D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he MU MV Ψ hΨ hΨg
      φ hφ hjφ degree)

variable (lam : FinitePlacesAbove K ℓ)

attribute [local instance] harrisCoefficientComponentAlgebra

local notation "Λ" => FiniteCompletion K lam.1
local notation "specialModule" M:max => Λ ⊗[Rcoeff] (limit (Hs M) : ModuleCat Rcoeff)
local notation "normalization" => ((traceWeight : ℕ) : Λ)⁻¹

/-- The λ-adic special-fibre trace of the normal inclusion. Form the limit of the weighted
stage traces, extend scalars to the coefficient field and divide by the weight. -/
def cmHarrisSpecialNormalModelLambdaTrace : specialModule MV →ₗ[Λ] specialModule MU :=
  normalization • (lim.map specialTrace).hom.baseChange Λ

local notation "specialLambdaTrace" => cmHarrisSpecialNormalModelLambdaTrace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ degree lam
local notation "genericLambdaTrace" => cmHarrisLambdaNormalTrace D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam degree U V hVU e he
local notation "eLambda" U:max M:max => cmHarrisLambdaSpecializationIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence geometry
  (hRigid U) M degree lam

/-- The λ-adic specialization isomorphisms intertwine the Harris normal trace and the trace
of the model on the geometric special fibre. -/
theorem cmHarrisNormalModelLambdaTrace_specialization :
    (eLambda U MU).hom.hom.comp genericLambdaTrace =
      (specialLambdaTrace).comp (eLambda V MV).hom.hom :=
  normalizedBaseChangeTrace_comm normalization
    (normalModelTrace_limit_comm D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he MU MV Ψ hΨ hΨg
      φ hφ hjφ degree)

local notation "Hlev" => cmHarrisLambdaLevelCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam degree

/-- Under the tower fixed-vector comparison, the level operator at the identity double coset
from `V` to `U` specializes to the λ-adic trace of the special-fibre correspondence. -/
theorem cmHarrisNormalLevelHeckeOperator_specialization (hfix : TowerFixedVectorComparison Hlev) :
    (eLambda U MU).hom.hom.comp (levelHeckeOperator Hlev
      (isLevelTrivial_cmHarrisLambdaLevelCohomology D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam degree)
      hfix U V 1) = (specialLambdaTrace).comp (eLambda V MV).hom.hom := by
  have hHecke := cmHarrisLambdaNormalTrace_eq_levelHeckeOperator D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
    lam degree U V hVU e he hfix
  exact (congrArg (fun t => (eLambda U MU).hom.hom.comp t) hHecke.symm).trans
    (cmHarrisNormalModelLambdaTrace_specialization D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he
      MU MV Ψ hΨ hΨg φ hφ hjφ degree lam)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
