import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedSemilinearTower
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticNormalAction
import Langlands.Geometry.Analytic.GroundFieldChangingEtaleSite
import Mathlib.GroupTheory.NoncommCoprod

/-! # Joint residual level and unramified Galois actions on the CM tower -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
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

open Langlands.Analytic (SpaceOverField)
open Langlands.Analytic.SpaceOverField
open Langlands.Global.FiniteCompletion
open Langlands.Sheaf.Equivariant

variable (v : Global.FinitePlace F)

local notation "Kloc" => Global.FiniteCompletion F v
local notation "GaloisGroup" => UnramifiedGaloisGroup v
local notation "semilinearTower" => cmUnramifiedSemilinearAnalyticTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]

local notation "ResidualGroup" => SmallCMResidualGroup D U V

private abbrev extendedResidualAction : Action (Action SpaceOverField.{0, 0} GaloisGroup) ResidualGroup :=
  letI := unramifiedBaseNormedField v
  letI := unramifiedBase_ultrametric v
  letI := unramifiedBase_complete v
  ((cmUnramifiedSemilinearScalarExtension v).mapAction ResidualGroup).obj
    (cmFieldAnalyticNormalQuotientAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q Kloc U V hVU)

private abbrev baseForgetting :=
  letI := unramifiedBaseNormedField v
  letI := unramifiedBase_ultrametric v
  letI := unramifiedBase_complete v
  cmFieldAnalyticNormalProjection D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q Kloc U V hVU

local notation "extendedResidual" => extendedResidualAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v U V hVU
local notation "baseProjection" => baseForgetting D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor q v U V hVU
private abbrev extendedForgetting : (extendedResidual).V ⟶ (semilinearTower).obj U :=
  (cmUnramifiedSemilinearScalarExtension v).map (baseProjection).hom

local notation "forgetLevel" => extendedForgetting D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v U V hVU

/-- At a normal inclusion the residual quotient acts by Galois-equivariant
transporters, giving the product action on the scalar-extended fine level. -/
def cmUnramifiedNormalSemilinearAction : Action SpaceOverField.{0, 0} (ResidualGroup × GaloisGroup) where
  V := (extendedResidual).V.V
  ρ := by
    let forget := Action.forget SpaceOverField GaloisGroup
    exact ((Functor.mapEnd (extendedResidual).V forget).comp (extendedResidual).ρ).noncommCoprod
      (extendedResidual).V.ρ (fun r σ => End.ext (((extendedResidual).ρ r).asHom.comm σ))

local notation "jointAction" => cmUnramifiedNormalSemilinearAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v U V hVU

/-- On the Galois factor the product action is the action of the semilinear tower. -/
theorem cmUnramifiedNormalSemilinearAction_galois (σ : GaloisGroup) :
    ((jointAction).ρ (1, σ)).asHom = (((semilinearTower).obj V).ρ σ).asHom := by
  change (((extendedResidual).V.ρ σ).asHom ≫ (((extendedResidual).ρ 1).asHom).hom) = _
  rw [map_one]
  exact Category.comp_id _

/-- On a representative of the residual quotient the product action restricts
to the actual inverse-right transporter at the fine level. -/
theorem cmUnramifiedNormalSemilinearAction_residual_mk (g : U.obj.subgroup) :
    ((jointAction).ρ (QuotientGroup.mk g, 1)).asHom =
      ((semilinearTower).map (smallCMNormalInverseArrow D U V hVU g)).hom := by
  change ((extendedResidual).V.ρ 1).asHom ≫
    (((extendedResidual).ρ (QuotientGroup.mk g)).asHom).hom = _
  rw [map_one, End.one_asHom, Category.id_comp]
  rfl

/-- The normal forgetting map is equivariant when the coarse action factors
through the unramified Galois group. -/
def cmUnramifiedNormalSemilinearProjection :
    jointAction ⟶ (Action.res SpaceOverField (MonoidHom.snd ResidualGroup GaloisGroup)).obj
      ((semilinearTower).obj U) where
  hom := (forgetLevel).hom
  comm g := by
    let coarse := (semilinearTower).obj U
    let fine := (extendedResidual).V
    let f : fine ⟶ coarse := forgetLevel
    let d : fine ⟶ fine := ((extendedResidual).ρ g.1).asHom
    change ((fine.ρ g.2).asHom ≫ d.hom) ≫ f.hom = f.hom ≫ (coarse.ρ g.2).asHom
    let extension := cmUnramifiedSemilinearScalarExtension v
    have hres := congrArg (fun a => (extension.map a).hom) ((baseProjection).comm g.1)
    simp only [Functor.map_comp, Action.comp_hom] at hres
    change d.hom ≫ f.hom = f.hom ≫ (extension.map (𝟙 _)).hom at hres
    have hid : d.hom ≫ f.hom = f.hom :=
      hres.trans (by rw [extension.map_id, Action.id_hom]; exact Category.comp_id _)
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun a => (fine.ρ g.2).asHom ≫ a) hid).trans (f.comm g.2))

/-- The equivariant projection has the original forgetting transporter as its underlying map. -/
theorem cmUnramifiedNormalSemilinearProjection_hom :
    (cmUnramifiedNormalSemilinearProjection D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v U V hVU).hom =
      ((semilinearTower).map (smallCMInclusion D hVU)).hom := rfl

private theorem continuous_product_action {H G : Type} [Group H] [Group G]
    [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace G]
    (A : Action (Action SpaceOverField.{0, 0} G) H)
    (hgal : Continuous (fun p : G × underlyingSpaceFunctor.obj A.V.V =>
      underlyingMap (A.V.ρ p.1).asHom p.2)) :
    Continuous (fun p : (H × G) × underlyingSpaceFunctor.obj A.V.V =>
      underlyingMap ((A.V.ρ p.1.2).asHom ≫ ((A.ρ p.1.1).asHom).hom) p.2) := by
  let X := underlyingSpaceFunctor.obj A.V.V
  let deck (r : H) : X ⟶ X := underlyingMap ((A.ρ r).asHom).hom
  have hdeck : Continuous (fun p : H × X => deck p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr (fun r => (deck r).hom.continuous)
  refine (hdeck.comp (continuous_fst.fst.prodMk (hgal.comp
    (continuous_fst.snd.prodMk continuous_snd)))).congr (fun p => ?_)
  have eq := underlyingSpaceFunctor.map_comp (A.V.ρ p.1.2).asHom ((A.ρ p.1.1).asHom).hom
  exact (congrArg (fun f : X ⟶ X => f p.2) eq).symm

/-- The product action is jointly continuous on the underlying analytic points.
The actual residual quotient topology is discrete. -/
theorem cmUnramifiedNormalSemilinearAction_continuous :
    Continuous (fun p : (ResidualGroup × GaloisGroup) × underlyingSpaceFunctor.obj (jointAction).V =>
      underlyingMap ((jointAction).ρ p.1).asHom p.2) := by
  let : DiscreteTopology ResidualGroup := cmAnalyticNormalResidual_discreteTopology D U V
  exact continuous_product_action (extendedResidual)
    (cmUnramifiedSemilinearAnalyticTower_continuous D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v V)

/-- The varying-field étale site of the fine level with the joint action on its tests. -/
def cmUnramifiedNormalSemilinearEtaleTopology :
    GrothendieckTopology (TwistedOver varyingFieldEtale (jointAction).ρAut) :=
  varyingFieldTwistedEtaleTopology (jointAction).ρAut

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
