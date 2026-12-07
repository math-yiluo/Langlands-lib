import Langlands.Shimura.PEL.HarrisKottwitzModelReverse

/-! # The stage trace of a normal inclusion on a coefficient model -/

noncomputable section

universe wS wR

set_option autoImplicit false
set_option hygiene false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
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

attribute [local instance] CMHarrisCoefficientModel.smooth CMHarrisCoefficientModel.proper

local notation "arithmeticTorsor" U:max V:max hVU:max =>
  cmNormalGeometricTorsor_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U V hVU q existence geometry (hRigid U)
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}

section Deck

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
  (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
  (Ψ : MV.model.left ⟶ MU.model.left) (hΨ : Ψ ≫ MU.model.hom = MV.model.hom)
  (hΨg : MV.genericInclusion ≫ Ψ =
    (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)
  (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
  (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
    (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion)

include hΨ hΨg hjφ in
/-- An endomorphism over the trait that extends a generic deck transformation lies over the
model of the normal inclusion. -/
theorem cmHarrisModelNormal_deck_over (γ : SmallCMResidualGroup D U V)
    (hφ : φ γ ≫ MV.model.hom = MV.model.hom) : φ γ ≫ Ψ = Ψ := by
  have : IsReduced MV.model.left :=
    SmoothReducedBase.isReduced_of_smooth_over_spec
      (CommRingCat.of (CMIntegralTraitRing v)) MV.model.left MV.model.hom
  have : IsDominant MV.genericInclusion :=
    ⟨TraitModel.dense_range_of_isPullback
      (cmHarrisCoefficientModel_traitPullback D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV)⟩
  refine ext_of_isDominant_of_isSeparated MU.model.hom ?_ MV.genericInclusion ?_
  · rw [Category.assoc, hΨ, hφ]
  · have hdeck := cmHarrisModelNormal_deck_generic D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MV hVU
      φ hjφ γ
    have hw : (((arithmeticTorsor U V hVU).val.ρ γ).asHom.left) ≫
        (schemes).map (smallCMInclusion D hVU) = (schemes).map (smallCMInclusion D hVU) :=
      MorphismProperty.Over.w ((arithmeticTorsor U V hVU).val.ρ γ).asHom
    rw [← Category.assoc, hdeck, Category.assoc, hΨg, ← Category.assoc, hw]

end Deck

section Stage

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

local notation "modelReverse" k:max => cmHarrisModelReverseMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he k
  MU MV Ψ hΨg

/-- The trace of the special fibre of a finite étale model of a normal inclusion, with the
reverse coefficient map induced by the lift of the generic reverse map. -/
def cmHarrisSpecialNormalModelStageTrace (degree : ℕ) (k : ℕᵒᵖ) :
    (cohomology (placeGeometricSpecialFibre v MV.model.hom) Rcoeff degree).obj
        ((inverseImage (placeGeometricSpecialProjection v MV.model.hom) Rcoeff).obj
          (MV.coefficients.obj k)) ⟶
      (cohomology (placeGeometricSpecialFibre v MU.model.hom) Rcoeff degree).obj
        ((inverseImage (placeGeometricSpecialProjection v MU.model.hom) Rcoeff).obj
          (MU.coefficients.obj k)) :=
  cmHarrisSpecialNormalStageTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q v ρ ℓ existence geometry hRigid degree U V hVU k MU MV Ψ hΨ hΨg
    φ hφ hjφ (modelReverse k)

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

local notation "eStage" U:max M:max degree:max => cmHarrisCohomologySpecializationNatIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence
  geometry (hRigid U) M degree

/-- For a finite étale model of a normal inclusion and its lifted deck transformations,
specialization carries the generic stage trace multiplied by the covering degree to the
special stage trace multiplied by the same degree. -/
theorem cmHarrisNormalModelStageTrace_specialization (degree : ℕ) (k : ℕᵒᵖ) :
    Fintype.card (SmallCMResidualGroup D U V) •
        (cmHarrisNormalStageTrace D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid U V hVU e
            he degree k ≫
          (eStage U MU degree).hom.app k) =
      Fintype.card (SmallCMResidualGroup D U V) •
        ((eStage V MV degree).hom.app k ≫
          cmHarrisSpecialNormalModelStageTrace D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V
            hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ degree k) :=
  cmHarrisNormalStageTrace_specialization D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid degree U V hVU
    e he k MU MV Ψ hΨ hΨg φ hφ hjφ (modelReverse k)
    (cmHarrisModelReverseMap_geometric D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e
      he k MU MV Ψ hΨ hΨg φ hφ hjφ)

end Stage

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
