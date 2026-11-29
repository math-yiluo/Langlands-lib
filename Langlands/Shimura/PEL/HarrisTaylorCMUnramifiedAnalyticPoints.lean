import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedAnalyticTower
import Langlands.Geometry.Analytic.SchemeAnalytificationBaseChangePointAction
import Langlands.Galois.Local.SeparableUnramifiedNormedAction

/-! # Semilinear points of the unramified CM analytic tower -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Global.FiniteCompletion

open Langlands.LocalGalois.Separable Langlands.LocalGalois.Separable.UnramifiedCompletion

variable {F : Type} [Field F] [NumberField F] (v : FinitePlace F)

/-- Joint evaluation of the Galois action on the completed coefficient field is continuous. -/
theorem completedUnramifiedGaloisAction_continuous :
    Continuous (fun x : UnramifiedGaloisGroup v × CompletedUnramified v =>
      completedUnramifiedGaloisAction v x.1 x.2) := by
  let := valuativeRel v
  let := isNonarchimedeanLocalField v
  exact completedFieldAut_continuous (FiniteCompletion F v)

/-- Each completed scalar has a continuous orbit for the Krull topology. -/
theorem completedUnramifiedGaloisAction_orbitContinuous (x : CompletedUnramified v) :
    Continuous (fun σ : UnramifiedGaloisGroup v => completedUnramifiedGaloisAction v σ x) := by
  let := valuativeRel v
  let := isNonarchimedeanLocalField v
  exact completedFieldAut_orbitContinuous (FiniteCompletion F v) x

end Langlands.Global.FiniteCompletion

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

open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Global.FiniteCompletion (CompletedUnramified completedUnramifiedArithmeticFrobenius)
open Langlands.Analytic.SchemeAnalytification

variable (v : Global.FinitePlace F)

local notation "Knr" => CompletedUnramified v
local notation "Kloc" => Global.FiniteCompletion F v
local notation "nrOver" => cmUnramifiedOverTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "nrSeparated" => cmFieldSeparatedTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q Knr
local notation "nrAnalytic" => cmUnramifiedAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "nrSchemeAut" => cmUnramifiedSchemeAut D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "arithmeticStructure" => cmSmallLevelArithmeticStructure D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

/-- The topological spaces of the actual unramified analytic tower. -/
abbrev cmUnramifiedAnalyticPointTower : SmallCMLevel D ⥤ TopCat :=
  nrAnalytic ⋙ localizedSpaceFunctor

local notation "points" => cmUnramifiedAnalyticPointTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

private theorem schemeAut_hom_app (σ : Knr ≃ₐ[Kloc] Knr) (U : SmallCMLevel D) :
    (nrSchemeAut σ).hom.app U =
      Langlands.Geometry.EtaleGaloisAction.baseChangeMap ((arithmeticStructure).app U)
        (σ.restrictScalars F) := by
  simp [cmUnramifiedSchemeAut, cmUnramifiedSchemeBaseChangeIso,
    RestrictedLevelTowerGalois.towerGaloisAut_hom_app]
  exact Category.id_comp _

local notation "baseChangeAt" => Langlands.Geometry.EtaleGaloisAction.baseChangeMap

/-- The actual scheme automorphism is semilinear on its base structure map. -/
theorem cmUnramifiedSchemeAut_over (σ : Knr ≃ₐ[Kloc] Knr) (U : SmallCMLevel D) :
    (nrSchemeAut σ).hom.app U ≫ ((nrOver).obj U).hom =
      twistedStructureMap ((nrOver).obj U).hom σ.toRingEquiv := by
  rw [schemeAut_hom_app]
  change Langlands.Geometry.EtaleGaloisAction.baseChangeMap ((arithmeticStructure).app U)
    (σ.restrictScalars F) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ _
  exact pullback.lift_snd _ _ _

private theorem cmUnramifiedSchemeAut_comp (σ τ : Knr ≃ₐ[Kloc] Knr) (U : SmallCMLevel D) :
    (nrSchemeAut σ).hom.app U ≫ (nrSchemeAut τ).hom.app U = (nrSchemeAut (σ * τ)).hom.app U := by
  rw [schemeAut_hom_app, schemeAut_hom_app, schemeAut_hom_app]
  exact Langlands.Geometry.EtaleGaloisAction.baseChangeMap_comp ((arithmeticStructure).app U)
    (σ.restrictScalars F) (τ.restrictScalars F)

private theorem cmUnramifiedSchemeAut_one (U : SmallCMLevel D) :
    (nrSchemeAut (1 : Knr ≃ₐ[Kloc] Knr)).hom.app U = 𝟙 _ := by
  rw [schemeAut_hom_app]
  exact Langlands.Geometry.EtaleGaloisAction.baseChangeMap_one ((arithmeticStructure).app U)

/-- The actual semilinear scheme automorphism gives the continuous map on the
underlying points of the corresponding analytic level. -/
def cmUnramifiedAnalyticPointMap (σ : Knr ≃ₐ[Kloc] Knr) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (U : SmallCMLevel D) : (points).obj U ⟶ (points).obj U := by
  let : LocallyOfFiniteType ((nrOver).obj U).hom := ((nrSeparated).obj U).property.1
  exact TopCat.ofHom (semilinearAnalytification Knr ((nrOver).obj U).hom ((nrOver).obj U).hom
    σ.toRingEquiv hσ ((nrSchemeAut σ).hom.app U)
    (cmUnramifiedSchemeAut_over D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q v σ U))

local notation "pointMap" => cmUnramifiedAnalyticPointMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "schemeOver" => cmUnramifiedSchemeAut_over D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

/-- The point map from a semilinear scheme automorphism commutes with every transporter. -/
def cmUnramifiedAnalyticPointEnd (σ : Knr ≃ₐ[Kloc] Knr) (hσ : ∀ x, ‖σ x‖ = ‖x‖) :
    points ⟶ points where
  app U := pointMap σ hσ U
  naturality {U V} k := by
    let f := ((nrOver).obj U).hom
    let s := ((nrOver).obj V).hom
    let a := ((nrOver).map k).left
    let : LocallyOfFiniteType f := ((nrSeparated).obj U).property.1
    let : LocallyOfFiniteType s := ((nrSeparated).obj V).property.1
    let : IsSeparated f := ((nrSeparated).obj U).property.2
    let : IsSeparated s := ((nrSeparated).obj V).property.2
    have ha : a ≫ s = f := Over.w ((nrOver).map k)
    have hm : ((points).map k).hom = MorphismExistence.analytification Knr f s a ha :=
      Localized.underlying_map Knr f s a ha
    apply TopCat.hom_ext
    change (pointMap σ hσ V).hom.comp ((points).map k).hom =
      ((points).map k).hom.comp (pointMap σ hσ U).hom
    rw [hm]
    exact semilinearAnalytification_naturality Knr f s σ.toRingEquiv hσ a ha
      ((nrSchemeAut σ).hom.app U) (schemeOver σ U) ((nrSchemeAut σ).hom.app V) (schemeOver σ V)
      ((nrSchemeAut σ).hom.naturality k)

local notation "pointEnd" => cmUnramifiedAnalyticPointEnd D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

private theorem pointEnd_congr {σ τ : Knr ≃ₐ[Kloc] Knr}
    {hσ : ∀ x, ‖σ x‖ = ‖x‖} {hτ : ∀ x, ‖τ x‖ = ‖x‖} (e : σ = τ) :
    pointEnd σ hσ = pointEnd τ hτ := by
  subst τ
  rfl

private theorem pointEnd_comp (σ τ : Knr ≃ₐ[Kloc] Knr)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hτ : ∀ x, ‖τ x‖ = ‖x‖) :
    pointEnd σ hσ ≫ pointEnd τ hτ = pointEnd (σ * τ) (fun x => (hσ (τ x)).trans (hτ x)) := by
  apply NatTrans.ext
  funext U
  apply TopCat.hom_ext
  let f := ((nrOver).obj U).hom
  let : LocallyOfFiniteType f := ((nrSeparated).obj U).property.1
  have hcomp := semilinearAnalytification_comp Knr f f σ.toRingEquiv hσ f τ.toRingEquiv hτ
    ((nrSchemeAut σ).hom.app U) (schemeOver σ U) ((nrSchemeAut τ).hom.app U) (schemeOver τ U)
  exact hcomp.trans (semilinearAnalytification_congr Knr f f rfl
    (cmUnramifiedSchemeAut_comp D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q v σ τ U))

private theorem pointEnd_one : pointEnd (1 : Knr ≃ₐ[Kloc] Knr) (fun _ => rfl) = 𝟙 points := by
  apply NatTrans.ext
  funext U
  apply TopCat.hom_ext
  let f := ((nrOver).obj U).hom
  let : LocallyOfFiniteType f := ((nrSeparated).obj U).property.1
  refine (semilinearAnalytification_congr Knr f f (τ := 1) (hτ := fun _ => rfl)
    (hj := by
      simp only [twistedStructureMap, semilinearSpecMap_one, Category.comp_id]
      exact Category.id_comp f)
    rfl (cmUnramifiedSchemeAut_one D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v U)).trans ?_
  exact (semilinearAnalytification_one Knr f f (𝟙 _) (Category.id_comp _)).trans
    ((MorphismExistence.existsUnique_isAnalytificationMap Knr f f (𝟙 _) (Category.id_comp _)).unique
      (MorphismExistence.isAnalytificationMap_analytification Knr f f (𝟙 _) (Category.id_comp _))
      (isAnalytificationMap_id Knr f))

omit [IsTotallyComplex F] [IsCMField F] in
private theorem inverse_preservesNorm (σ : Knr ≃ₐ[Kloc] Knr) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (x : Knr) : ‖σ⁻¹ x‖ = ‖x‖ := by
  have e : ‖σ (σ.symm x)‖ = ‖σ.symm x‖ := hσ _
  simpa only [AlgEquiv.coe_inv, AlgEquiv.apply_symm_apply] using e.symm

/-- A norm-preserving scalar automorphism induces an automorphism of the entire
analytic point tower. Its inverse is induced by the inverse scalar automorphism. -/
def cmUnramifiedAnalyticPointAut (σ : Knr ≃ₐ[Kloc] Knr) (hσ : ∀ x, ‖σ x‖ = ‖x‖) :
    points ≅ points where
  hom := pointEnd σ hσ
  inv := pointEnd σ⁻¹ (inverse_preservesNorm v σ hσ)
  hom_inv_id := (pointEnd_comp D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q v σ σ⁻¹ hσ (inverse_preservesNorm v σ hσ)).trans
      ((pointEnd_congr D C preservation composition unitCoherence associativity comparison symmetry
        stability square universality dualityNaturality polarizationStability compatibility h htor q v
        (mul_inv_cancel σ)).trans
          (pointEnd_one D C preservation composition unitCoherence associativity comparison symmetry
            stability square universality dualityNaturality polarizationStability compatibility h htor q v))
  inv_hom_id := (pointEnd_comp D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q v σ⁻¹ σ (inverse_preservesNorm v σ hσ) hσ).trans
      ((pointEnd_congr D C preservation composition unitCoherence associativity comparison symmetry
        stability square universality dualityNaturality polarizationStability compatibility h htor q v
        (inv_mul_cancel σ)).trans
          (pointEnd_one D C preservation composition unitCoherence associativity comparison symmetry
            stability square universality dualityNaturality polarizationStability compatibility h htor q v))

local notation "pointAut" => cmUnramifiedAnalyticPointAut D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

/-- The arithmetic Frobenius on the underlying points of the unramified CM analytic tower. -/
def cmUnramifiedAnalyticPointFrobenius : points ≅ points :=
  pointAut (completedUnramifiedArithmeticFrobenius v)
    (Global.FiniteCompletion.completedUnramifiedArithmeticFrobenius_norm v)

open Langlands.Global.FiniteCompletion
  (UnramifiedGaloisGroup completedUnramifiedGaloisAction completedUnramifiedGaloisAction_norm
    completedUnramifiedGaloisAction_orbitContinuous)

/-- The unramified Galois action by continuous scheme-induced maps on the point tower.
It is valued in the opposite group because the spectrum map is contravariant in the field. -/
def cmUnramifiedAnalyticPointGaloisAction : UnramifiedGaloisGroup v →* (Aut points)ᵐᵒᵖ where
  toFun σ := MulOpposite.op (Aut.of (pointAut (completedUnramifiedGaloisAction v σ)
    (completedUnramifiedGaloisAction_norm v σ)))
  map_one' := by
    apply MulOpposite.unop_injective
    apply Aut.ext
    apply Iso.ext
    exact (pointEnd_congr D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q v (map_one (completedUnramifiedGaloisAction v))).trans
      (pointEnd_one D C preservation composition unitCoherence associativity comparison symmetry
        stability square universality dualityNaturality polarizationStability compatibility h htor q v)
  map_mul' σ τ := by
    apply MulOpposite.unop_injective
    apply Aut.ext
    apply Iso.ext
    exact (pointEnd_congr D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q v (map_mul (completedUnramifiedGaloisAction v) σ τ)).trans
        (pointEnd_comp D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality dualityNaturality polarizationStability compatibility
          h htor q v (completedUnramifiedGaloisAction v σ) (completedUnramifiedGaloisAction v τ)
          (completedUnramifiedGaloisAction_norm v σ) (completedUnramifiedGaloisAction_norm v τ)).symm

/-- The scheme-induced unramified Galois action is jointly continuous in the Krull group
and the analytic point at each CM level. -/
def cmUnramifiedAnalyticPointEvaluation (U : SmallCMLevel D) :
    C(UnramifiedGaloisGroup v × (points).obj U, (points).obj U) := by
  let f := (arithmeticStructure).app U
  letI : LocallyOfFiniteType (baseChangedStructure (K := Knr) f) := ((nrSeparated).obj U).property.1
  let σ (t : UnramifiedGaloisGroup v) : Knr ≃ₐ[F] Knr :=
    (completedUnramifiedGaloisAction v t).restrictScalars F
  have hcont (c : Knr) : Continuous (fun t => σ t c) :=
    completedUnramifiedGaloisAction_orbitContinuous v c
  change C(UnramifiedGaloisGroup v × Space Knr (baseChangedStructure f), Space Knr (baseChangedStructure f))
  exact baseChangePointEvaluation Knr f σ (completedUnramifiedGaloisAction_norm v) hcont

/-- The jointly continuous evaluation is the evaluation of the semilinear
automorphisms used in the tower Galois action. -/
theorem cmUnramifiedAnalyticPointEvaluation_apply (U : SmallCMLevel D) (σ : UnramifiedGaloisGroup v)
    (z : (points).obj U) :
    cmUnramifiedAnalyticPointEvaluation D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v U (σ, z) =
      pointMap (completedUnramifiedGaloisAction v σ) (completedUnramifiedGaloisAction_norm v σ) U z := by
  let f := (arithmeticStructure).app U
  let s := baseChangedStructure (K := Knr) f
  let : LocallyOfFiniteType s := ((nrSeparated).obj U).property.1
  let a := completedUnramifiedGaloisAction v σ
  let hₐ := completedUnramifiedGaloisAction_norm v σ
  let z₀ : Space Knr s := z
  change baseChangePointMap Knr f (a.restrictScalars F) hₐ z₀ =
    semilinearAnalytification Knr s s a.toRingEquiv hₐ ((nrSchemeAut a).hom.app U)
      (schemeOver a U) z₀
  have he : (nrSchemeAut a).hom.app U = baseChangeAt f (a.restrictScalars F) :=
    schemeAut_hom_app D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor q v a U
  exact DFunLike.congr_fun (semilinearAnalytification_congr Knr s s rfl he).symm z₀

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
