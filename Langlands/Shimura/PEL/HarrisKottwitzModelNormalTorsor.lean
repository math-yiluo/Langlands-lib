import Langlands.Shimura.PEL.HarrisKottwitzPlaceSpecialTorsor
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel
import Langlands.Shimura.PEL.HarrisTaylorCMNormalSmoothTorsor
import Langlands.AlgebraicGeometry.DominantUnramifiedEtaleProof
import Langlands.AlgebraicGeometry.FiniteEtale.TraitModelDeckAction
import Langlands.Geometry.EtaleTorsorSectionTrace

/-! # The torsor of a normal inclusion of levels on the integral models

For a normal inclusion `V ≤ U` of small levels of the Harris tower, the forgetful map of level
schemes is a finite geometric torsor under `U / V`. Given coefficient models of the two levels
at a finite place `v`, a finite étale model `Ψ` of the forgetful map and model endomorphisms
`φ γ` over `Ψ` restricting to the deck transformations, this module builds the torsor on the
model of `U`, and its restriction to the geometric special fibre at `v`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Geometry.EtaleTorsorTrace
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
local notation "πU" U:max => (cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).app U
local notation "geometricOver" U:max => (cmGeometricOverTower D C preservation composition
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


attribute [local instance] CMHarrisCoefficientModel.smooth CMHarrisCoefficientModel.proper

local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "overTower" => representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen
local notation "arithmeticTorsor" U:max V:max hVU:max =>
  cmNormalGeometricTorsor_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U V hVU q existence geometry (hRigid U)
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}

/-- The generic-fibre square of a coefficient model, with the generic point of the trait
written as the spectrum of the inclusion of the trait ring into `F`. -/
theorem cmHarrisCoefficientModel_traitPullback (U : SmallCMLevel D)
    (M : CMHarrisCoefficientModel v (levelOver U) (systemAt U)) :
    IsPullback M.genericInclusion (levelOver U).hom M.model.hom
      (Spec.map (CommRingCat.ofHom (algebraMap (CMIntegralTraitRing v) F))) :=
  M.genericPullback

variable (U V : SmallCMLevel D)
  (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
  (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
  (Ψ : MV.model.left ⟶ MU.model.left) [Etale Ψ] [IsFinite Ψ]
  (hΨ : Ψ ≫ MU.model.hom = MV.model.hom)

/-- The finite étale cover `Ψ` of the model of `U`. -/
def cmHarrisModelNormalCover : Cover MU.model.left :=
  ⟨Over.mk Ψ, ‹IsFinite Ψ›, ‹Etale Ψ›⟩

@[simp] theorem cmHarrisModelNormalCover_left :
    (cmHarrisModelNormalCover D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU MV
      Ψ).obj.left = MV.model.left := rfl

@[simp] theorem cmHarrisModelNormalCover_hom :
    (cmHarrisModelNormalCover D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU MV
      Ψ).obj.hom = Ψ := rfl

variable (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  (hΨg : MV.genericInclusion ≫ Ψ =
    (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)

omit [Etale Ψ] [IsFinite Ψ] in
include hΨ hΨg in
/-- The generic fibre of the model `Ψ` is the forgetful map of level schemes: the square of
generic inclusions over `Ψ` is a pullback. -/
theorem cmHarrisModelNormal_isPullback :
    IsPullback MV.genericInclusion ((schemes).map (smallCMInclusion D hVU)) Ψ
      MU.genericInclusion := by
  refine IsPullback.of_bot ?_ hΨg MU.genericPullback
  have hover : (schemes).map (smallCMInclusion D hVU) ≫ (levelOver U).hom =
      (levelOver V).hom :=
    Over.w ((overTower).map (smallCMInclusion D hVU))
  rw [hover, hΨ]
  exact MV.genericPullback

/-! ## The deck action on the model -/

variable [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
  (hφ : ∀ γ, φ γ ≫ Ψ = Ψ)
  (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
    (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion)

include hjφ in
/-- On the generic fibre, each `φ γ` is the deck transformation of `γ` on the torsor of the
normal inclusion. -/
theorem cmHarrisModelNormal_deck_generic (γ : SmallCMResidualGroup D U V) :
    MV.genericInclusion ≫ φ γ =
      (((arithmeticTorsor U V hVU).val.ρ γ).asHom.left) ≫ MV.genericInclusion := by
  induction γ using QuotientGroup.induction_on with
  | H g => exact hjφ g

/-- **The deck action on the model.** The model endomorphisms `φ γ` over `Ψ` that restrict to
the deck transformations of the torsor of the normal inclusion `V ≤ U` form an action of
`U / V` on the finite étale cover `Ψ` of the model of `U`. -/
def cmHarrisModelNormalAction :
    Action (Cover MU.model.left) (SmallCMResidualGroup D U V) :=
  modelDeckAction (arithmeticTorsor U V hVU).val
    (cmHarrisModelNormalCover D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU MV Ψ)
    φ (cmHarrisCoefficientModel_traitPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U MU)
    (cmHarrisModelNormal_isPullback D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU MV Ψ
      hΨ hVU hΨg)
    hφ
    (cmHarrisModelNormal_deck_generic D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MV hVU φ
      hjφ)

/-- The deck action on the model as an action on an étale scheme over the model of `U`. -/
abbrev cmHarrisModelNormalTorsor :
    Action MU.model.left.Etale (SmallCMResidualGroup D U V) :=
  ((coverToEtale MU.model.left).mapAction (SmallCMResidualGroup D U V)).obj
    (cmHarrisModelNormalAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU MV Ψ
      hΨ hVU hΨg φ hφ hjφ)

local notation "modelTorsor" => cmHarrisModelNormalTorsor D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ

@[simp] theorem cmHarrisModelNormalTorsor_V_left : (modelTorsor).V.left = MV.model.left := rfl

@[simp] theorem cmHarrisModelNormalTorsor_V_hom : (modelTorsor).V.hom = Ψ := rfl

@[simp] theorem cmHarrisModelNormalTorsor_ρ_left (γ : SmallCMResidualGroup D U V) :
    ((modelTorsor).ρ γ).asHom.left = φ γ := rfl

/-- **The model torsor.** The deck action on the model is a finite geometric `U / V`-torsor
over the model of `U`. -/
theorem cmHarrisModelNormalTorsor_isFiniteGeometricTorsor :
    IsFiniteGeometricTorsor MU.model.left (modelTorsor) :=
  modelDeckAction_isFiniteGeometricTorsor (arithmeticTorsor U V hVU).val
    (cmHarrisModelNormalCover D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU MV Ψ)
    φ (cmHarrisCoefficientModel_traitPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U MU)
    (cmHarrisModelNormal_isPullback D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU MV Ψ
      hΨ hVU hΨg)
    hφ
    (cmHarrisModelNormal_deck_generic D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MV hVU φ
      hjφ)
    (arithmeticTorsor U V hVU).property

/-! ## The torsor on the geometric special fibre -/

/-- **The special torsor.** The restriction of the model torsor to the geometric special fibre
at `v`: the geometric special fibre of the model of `V` over that of `U`, with the maps of
geometric special fibres induced by the `φ γ`. -/
def cmHarrisSpecialNormalTorsor :
    Action (placeGeometricSpecialFibre v MU.model.hom).Etale (SmallCMResidualGroup D U V) :=
  placeSpecialAction v MU.model.hom (modelTorsor) MV.model.hom hΨ

local notation "specialTorsor" => cmHarrisSpecialNormalTorsor D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ

@[simp] theorem cmHarrisSpecialNormalTorsor_V_left :
    (specialTorsor).V.left = placeGeometricSpecialFibre v MV.model.hom := rfl

/-- The projection of the special torsor is the map of geometric special fibres of `Ψ`. -/
theorem cmHarrisSpecialNormalTorsor_proj :
    proj (specialTorsor) = placeGeometricSpecialFibreMap v MU.model.hom MV.model.hom Ψ hΨ := rfl

/-- The deck transformation of `γ` on the special torsor is the map of geometric special
fibres of `φ γ`. -/
theorem cmHarrisSpecialNormalTorsor_deck (γ : SmallCMResidualGroup D U V) :
    deck (specialTorsor) γ = placeGeometricSpecialFibreMap v MV.model.hom MV.model.hom (φ γ)
      (by rw [← hΨ, ← Category.assoc, hφ]) := rfl

/-- The special torsor is a finite geometric `U / V`-torsor over the geometric special fibre of
the model of `U`. -/
theorem cmHarrisSpecialNormalTorsor_isFiniteGeometricTorsor :
    IsFiniteGeometricTorsor (placeGeometricSpecialFibre v MU.model.hom) (specialTorsor) :=
  placeSpecialAction_isFiniteGeometricTorsor v MU.model.hom (modelTorsor) MV.model.hom hΨ
    (cmHarrisModelNormalTorsor_isFiniteGeometricTorsor D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
      hRigid U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
