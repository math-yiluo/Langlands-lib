import Langlands.AlgebraicGeometry.DominantUnramifiedEtaleProof
import Langlands.AlgebraicGeometry.Picard.RelativeDualSchemeExistenceProof
import Langlands.AlgebraicGeometry.Picard.RelativeDualSchemeGeometryProof
import Langlands.Geometry.Analytic.SchemeAnalytificationGaloisCover
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticEtaleLevels
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticNormalAction
import Langlands.Shimura.PEL.HarrisTaylorCMKernelSchemeIsomorphism
import Langlands.Shimura.PEL.HarrisTaylorCMNormalEtale
import Langlands.Shimura.PEL.HarrisTaylorCMNormalSmoothEtale

/-! # Normal Galois covers of the analytic CM tower -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false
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
open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.SaturatedAtlasPresentation

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra F K]
  (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]

local notation "Γ" => SmallCMResidualGroup D U V
local notation "ιVU" => smallCMInclusion D hVU
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen
local notation "baseAction" => representedCMNormalQuotientBaseAction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen U V hVU
local notation "baseInclusion" => ObjectProperty.ι
  (ComponentwiseAdmissibleCMBase D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality)
local notation "baseChange" => baseInclusion ⋙ Over.pullback (cmFieldExtensionMap (F := F) K)
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "originalAction" => representedCMNormalQuotientAction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen U V hVU
local notation "fieldOver" => cmFieldOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K
local notation "fieldSchemes" => cmFieldSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K
local notation "separatedTower" => cmFieldSeparatedTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K
local notation "anTower" => cmFieldAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K
local notation "projection" => cmFieldProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K
local notation "overAction" => (Functor.mapAction (baseChange) (Γ)).obj (baseAction)
local notation "Rigid" => CMGeometricCoarseRigidity D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor

/-- The original normal quotient action after field base change, viewed in the
full category of separated schemes locally of finite type. -/
def cmFieldSeparatedNormalQuotientAction :
    Action (separatedLocallyFiniteTypeOver K).FullSubcategory (Γ) where
  V := (separatedTower).obj V
  ρ :=
    { toFun := fun g => End.of (ObjectProperty.homMk (((overAction).ρ g).asHom))
      map_one' := by
        apply End.ext
        apply ObjectProperty.hom_ext
        exact congrArg End.asHom (overAction).ρ.map_one
      map_mul' g δ := by
        apply End.ext
        apply ObjectProperty.hom_ext
        exact congrArg End.asHom ((overAction).ρ.map_mul g δ) }

local notation "separatedAction" => cmFieldSeparatedNormalQuotientAction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K U V hVU
local notation "deck" => (separatedAction).ρAut
local notation "p" => (separatedTower).map ιVU
local notation "anAction" => cmFieldAnalyticNormalQuotientAction D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K U V hVU

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp]
theorem cmFieldSeparatedNormalQuotientAction_mk (g : U.obj.subgroup) :
    ((separatedAction).ρ (QuotientGroup.mk g)).asHom =
      (separatedTower).map (smallCMNormalInverseArrow D U V hVU g) := rfl

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem deck_projection (g : Γ) :
    (deck g).asIso.hom.hom.left ≫ (projection).app V =
      (projection).app V ≫ ((originalAction).ρ g).asHom := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    exact (projection).naturality (smallCMNormalInverseArrow D U V hVU g)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem deck_over (g : Γ) : (deck g).asIso.hom ≫ p = p := by
  let forget := (baseInclusion) ⋙ Over.forget (Spec (.of F))
  have hbase : ((baseAction).ρ g).asHom ≫ (baseTower).map ιVU = (baseTower).map ιVU := by
    apply forget.map_injective
    rw [Functor.map_comp]
    exact representedCMNormalProjection_invariant D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor chosen U V hVU g
  apply ObjectProperty.hom_ext
  change (baseChange).map ((baseAction).ρ g).asHom ≫ (baseChange).map ((baseTower).map ιVU) =
    (baseChange).map ((baseTower).map ιVU)
  rw [← Functor.map_comp, hbase]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem existsUnique_field_transport (hRigid : Rigid U.obj)
    (Ω : Type) [Field Ω] (a b : Spec (.of Ω) ⟶ (fieldSchemes).obj V)
    (hab : a ≫ (fieldSchemes).map ιVU = b ≫ (fieldSchemes).map ιVU) :
    ∃! g : Γ, a ≫ (deck g).asIso.hom.hom.left = b := by
  have hOriginal : (a ≫ (projection).app V) ≫ (schemes).map ιVU =
      (b ≫ (projection).app V) ≫ (schemes).map ιVU := by
    simp only [Category.assoc, ← (projection).naturality ιVU]
    simpa only [Category.assoc] using congrArg
      (fun f => f ≫ (projection).app U) hab
  have hScalar : a ≫ ((fieldOver).obj V).hom = b ≫ ((fieldOver).obj V).hom := by
    have hInclus : (fieldSchemes).map ιVU ≫ ((fieldOver).obj U).hom =
        ((fieldOver).obj V).hom := Over.w ((fieldOver).map ιVU)
    simpa only [Category.assoc, hInclus] using congrArg
      (fun f => f ≫ ((fieldOver).obj U).hom) hab
  have fieldPullback := cmFieldSchemeTower_isPullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q K V
  let : IsIso (representedCMNormalKernelComparison D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor chosen U V hVU) :=
    cmNormalKernelComparison_isIso_of_dualGeometry D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor U V hVU q
      relativeDualSchemeExistence relativeDualSchemeGeometry hRigid
  obtain ⟨g, hg, huniq⟩ := representedCMNormal_existsUnique_transport D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor chosen U V hVU Ω
    (a ≫ (projection).app V) (b ≫ (projection).app V) hOriginal
  refine ⟨g, fieldPullback.hom_ext ?_ ?_, ?_⟩
  · simpa only [Category.assoc, deck_projection] using hg
  · have hDeck : (deck g).asIso.hom.hom.left ≫ ((fieldOver).obj V).hom =
        ((fieldOver).obj V).hom :=
      Over.w (deck g).asIso.hom.hom
    simpa only [Category.assoc, hDeck] using hScalar
  · intro δ hδ
    apply huniq δ
    simpa only [Category.assoc, deck_projection] using congrArg
      (fun f => f ≫ (projection).app V) hδ

/-- Normal forgetting at represented CM levels analytifies to a Galois cover
with the original residual group and its inverse-right action. -/
def cmFieldAnalyticNormalGaloisCover (hRigid : Rigid U.obj) :
    AnalyticGaloisCover (Γ) ((anTower).map ιVU) := by
  have hEtale := cmNormalProjection_etale_of_dominantCriterion D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U V hVU q relativeDualSchemeExistence
    relativeDualSchemeGeometry hRigid DominantUnramifiedEtaleProof.dominantUnramifiedEtale
  letI : Etale (p).hom.left := cmFieldSchemeTower_map_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q K ιVU hEtale
  have hSurj : Surjective ((schemes).map ιVU) :=
    ⟨cmSchemeTower_map_surjective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q relativeDualSchemeExistence relativeDualSchemeGeometry ιVU⟩
  exact analytificationGaloisCover K (p) (deck)
    (deck_over D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q K U V hVU)
    (cmFieldSchemeTower_map_surjective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q K ιVU hSurj).surj
    (existsUnique_field_transport D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q K U V hVU hRigid)

local notation "cover" => cmFieldAnalyticNormalGaloisCover D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q K U V hVU

/-- The deck maps of the cover are those of the analytic normal quotient action. -/
theorem cmFieldAnalyticNormalGaloisCover_deck (hRigid : Rigid U.obj) :
    (cover hRigid).deck = (anAction).ρAut := by
  apply MonoidHom.ext
  intro g
  apply Aut.ext
  apply Iso.ext
  induction g using QuotientGroup.induction_on with
  | H g => rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
