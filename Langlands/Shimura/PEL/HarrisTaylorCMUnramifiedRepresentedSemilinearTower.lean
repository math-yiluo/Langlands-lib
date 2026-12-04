import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedAnalyticBaseChange
import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedSemilinearTower

/-! # Semilinear action on the analytifications of the represented unramified levels -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

section TransportAction

variable {I V G : Type*} [Category I] [Category V] [Group G]

private def actionOnIsoSource {M : Action V G} {X : V} (e : X ≅ M.V) : Action V G where
  V := X
  ρ := Aut.toEnd.comp ((Aut.autMulEquivOfIso e.symm).toMonoidHom.comp M.ρAut)

private theorem actionOnIsoSource_comm {M : Action V G} {X : V} (e : X ≅ M.V) (σ : G) :
    ((actionOnIsoSource e).ρ σ).asHom ≫ e.hom = e.hom ≫ (M.ρ σ).asHom := by
  change (e.hom ≫ (M.ρ σ).asHom ≫ e.inv) ≫ e.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def actionOnIsoSourceFunctor (F : I ⥤ V) (T : I ⥤ Action V G)
    (e : F ≅ T ⋙ Action.forget V G) : I ⥤ Action V G where
  obj i := actionOnIsoSource (e.app i)
  map {i j} f :=
    { hom := F.map f
      comm := fun σ => by
        have h : F.map f ≫ (e.app j).hom = (e.app i).hom ≫ (T.map f).hom := e.hom.naturality f
        apply (cancel_mono (e.app j).hom).mp
        simp only [Category.assoc, h, reassoc_of% h, actionOnIsoSource_comm,
          reassoc_of% actionOnIsoSource_comm (e.app i) σ]
        exact congrArg ((e.app i).hom ≫ ·) ((T.map f).comm σ) }
  map_id i := Action.hom_ext _ _ (F.map_id i)
  map_comp f g := Action.hom_ext _ _ (F.map_comp f g)

private def actionOnIsoSourceFunctorIso (F : I ⥤ V) (T : I ⥤ Action V G)
    (e : F ≅ T ⋙ Action.forget V G) : actionOnIsoSourceFunctor F T e ≅ T :=
  NatIso.ofComponents (fun i => Action.mkIso (e.app i) (actionOnIsoSource_comm (e.app i)))
    (fun f => Action.hom_ext _ _ (e.hom.naturality f))

private theorem continuous_pointAction_of_iso [TopologicalSpace G] (S : V ⥤ TopCat)
    {M N : Action V G} (e : M ≅ N)
    (h : Continuous (fun p : G × S.obj N.V => S.map (N.ρ p.1).asHom p.2)) :
    Continuous (fun p : G × S.obj M.V => S.map (M.ρ p.1).asHom p.2) := by
  let i := S.map e.hom.hom
  let j := S.map e.inv.hom
  refine (j.hom.continuous.comp (h.comp (continuous_fst.prodMk (i.hom.continuous.comp continuous_snd)))).congr ?_
  intro p
  have w : (M.ρ p.1).asHom = e.hom.hom ≫ (N.ρ p.1).asHom ≫ e.inv.hom := by
    rw [← Category.assoc, ← e.hom.comm, Category.assoc, Action.hom_inv_hom, Category.comp_id]
  rw [w, Functor.map_comp, Functor.map_comp]
  rfl

end TransportAction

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
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationEquivalence)
open Langlands.Analytic.CompleteUltrametricField (localizedExtend)
open Langlands.Analytic.SaturatedAtlasPresentation (LocalizedCategory)
open Langlands.Global.FiniteCompletion

variable (v : Global.FinitePlace F)

local notation "K₁" => unramifiedCompletedAnalyticField v
local notation "GaloisGroup" => UnramifiedGaloisGroup v

private abbrev saturation :
    (K₁).CompatibleAnalyticCategory.{0, 0} ≌ LocalizedCategory.{0, 0, 0} (K := K₁) :=
  localizedSaturationEquivalence (K := K₁)

local notation "represented" => cmUnramifiedAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "semilinear" => cmUnramifiedSemilinearAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

/-- The analytification of the represented unramified tower in the category
 where the ground field can vary. -/
abbrev cmUnramifiedRepresentedVaryingFieldTower : SmallCMLevel D ⥤ SpaceOverField.{0, 0} :=
  (represented ⋙ (saturation v).inverse) ⋙ fixedFieldAnalyticInclusion K₁

local notation "representedVarying" => cmUnramifiedRepresentedVaryingFieldTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

/-- The actual represented analytifications agree with the scalar-extended
 spaces carrying the semilinear action. This comparison is natural in all
 transporter maps. -/
def cmUnramifiedRepresentedSemilinearComparison :
    representedVarying ≅ semilinear ⋙ Action.forget SpaceOverField GaloisGroup := by
  let sat := saturation v
  let ext := (cmUnramifiedCompatibleBaseAnalyticTower D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v) ⋙ localizedExtend (unramifiedAnalyticFieldInclusion v)
  let e₁ := cmUnramifiedAnalyticBaseChangeIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v
  let e₂ := cmUnramifiedScalarExtendedSaturationIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v
  let e : represented ≅ ext ⋙ sat.functor := e₁.symm ≪≫ e₂
  let compare : represented ⋙ sat.inverse ≅ ext :=
    Functor.isoWhiskerRight e sat.inverse ≪≫ Functor.associator ext sat.functor sat.inverse ≪≫
      Functor.isoWhiskerLeft ext sat.unitIso.symm ≪≫ Functor.rightUnitor ext
  exact Functor.isoWhiskerRight compare (fixedFieldAnalyticInclusion K₁)

local notation "semilinearComparison" => cmUnramifiedRepresentedSemilinearComparison D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

/-- The analytic semilinear action on each represented unramified level,
 with the original analytic transporter maps as its equivariant arrows. -/
def cmUnramifiedRepresentedSemilinearTower : SmallCMLevel D ⥤ Action SpaceOverField.{0, 0} GaloisGroup :=
  actionOnIsoSourceFunctor representedVarying semilinear semilinearComparison

local notation "representedAction" => cmUnramifiedRepresentedSemilinearTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

/-- Equivariant identification with coefficient scalar extension on every level and transporter. -/
def cmUnramifiedRepresentedSemilinearTowerIso : representedAction ≅ semilinear :=
  actionOnIsoSourceFunctorIso representedVarying semilinear semilinearComparison

/-- Forgetting the transferred action recovers the represented analytic tower. -/
theorem cmUnramifiedRepresentedSemilinearTower_forget :
    representedAction ⋙ Action.forget SpaceOverField GaloisGroup = representedVarying := rfl

/-- Joint continuity of the transferred action on the actual represented analytic points. -/
theorem cmUnramifiedRepresentedSemilinearTower_continuous (U : SmallCMLevel D) :
    Continuous (fun p : GaloisGroup × underlyingSpaceFunctor.obj ((representedAction).obj U).V =>
      underlyingMap (((representedAction).obj U).ρ p.1).asHom p.2) := by
  let e : (representedAction).obj U ≅ (semilinear).obj U :=
    (cmUnramifiedRepresentedSemilinearTowerIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v).app U
  refine continuous_pointAction_of_iso underlyingSpaceFunctor e ?_
  exact cmUnramifiedSemilinearAnalyticTower_continuous D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v U

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
