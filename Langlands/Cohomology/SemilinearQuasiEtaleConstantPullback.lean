import Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback
import Langlands.Geometry.Analytic.FixedFieldEtaleQuasiEtaleTransfer
import Langlands.Sheaf.Equivariant.LocalActionConstant

/-!
# Constant coefficients and pullback on smooth semilinear quasi-étale cohomology

Let `f : X ⟶ Y` be an arrow of `SpaceOverField` with `hf : QuasiEtaleTransfer f`, and
let `G` act on `X` and `Y` through `ρX` and `ρY` with `f` equivariant. Twisted
postcomposition with `f` is continuous and cocontinuous for the twisted compact-probe
topologies, so restriction along it commutes with sheafification. Hence the pullback
of the constant sheaf of a module `N` on the twisted site of `Y` is the constant sheaf
of `N` on the twisted site of `X`, as discrete sheaves. Composing with
`smoothCohomologyPullback` gives the pullback map on smooth cohomology with constant
coefficients, natural in the coefficient module. The last section specializes it to
étale maps of Hausdorff spaces over a fixed field after coefficient-equivariant scalar
extension.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic Langlands.Analytic.SpaceOverField
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver
open Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison
open Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback

universe u v z w

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback

variable (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R

private theorem twistedHasSheafify {G : Type z} [Group G] {X : SpaceOverField.{u, v}}
    (ρ : G →* Aut X) :
    HasSheafify (twistedTopology ρ (varyingFieldQuasiEtaleTopology X)) M :=
  haveI := essentiallySmallSelf.{w} (TwistedOver varyingFieldQuasiEtale ρ)
  hasSheafifyEssentiallySmallSite _ M

private theorem twistedHasWeakSheafify {G : Type z} [Group G] {X : SpaceOverField.{u, v}}
    (ρ : G →* Aut X) :
    HasWeakSheafify (twistedTopology ρ (varyingFieldQuasiEtaleTopology X)) M :=
  haveI := twistedHasSheafify.{u, v, z, w} R ρ
  inferInstance

set_option hygiene false in
/-- The constant smooth sheaf functor on the twisted compact-probe site of an action `P`. -/
local notation "CS" P => @discreteConstantSheaf _ _ _ _ _ (semilinearCompactLiftSystem P)
  (twistedTopology P (varyingFieldQuasiEtaleTopology _)) R _
  (twistedHasWeakSheafify.{u, v, z, w} R P) inferInstance

section Generic

variable {G : Type z} [Group G] {X Y : SpaceOverField.{u, v}} {f : X ⟶ Y} (hf : QuasiEtaleTransfer f)
  (ρX : G →* Aut X) (ρY : G →* Aut Y)
  (hρ : ∀ g : G, (ρX g).asIso.hom ≫ f = f ≫ (ρY g).asIso.hom)

set_option hygiene false in
local notation "JX" => twistedTopology ρX (varyingFieldQuasiEtaleTopology X)
set_option hygiene false in
local notation "JY" => twistedTopology ρY (varyingFieldQuasiEtaleTopology Y)
set_option hygiene false in
local notation "Φ" => twistedQuasiEtalePostcompose hf ρX ρY hρ

/-- Twisted postcomposition with `f` is cocontinuous: a sieve on the image of a
twisted test object covers when its ordinary arrows cover, and ordinary
postcomposition is cocontinuous. -/
theorem twistedQuasiEtalePostcompose_isCocontinuous : (Φ).IsCocontinuous JX JY where
  cover_lift {_ S} hS :=
    (quasiEtalePostcompose hf).cover_lift (varyingFieldQuasiEtaleTopology X)
      (varyingFieldQuasiEtaleTopology Y) (S := Sieve.functorPullback (ι varyingFieldQuasiEtale ρY) S)
      hS

/-- Twisted postcomposition with `f` is continuous: a presheaf on a twisted site is a
sheaf when its restriction to ordinary test objects is, and ordinary postcomposition
is continuous. -/
theorem twistedQuasiEtalePostcompose_isContinuous : (Φ).IsContinuous JX JY where
  op_comp_isSheaf_of_types F := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact (TwistedOver.isSheaf_iff_isSheaf_comp (varyingFieldQuasiEtaleTopology X) _).2
      ((quasiEtalePostcompose hf).op_comp_isSheaf (varyingFieldQuasiEtaleTopology X)
        (varyingFieldQuasiEtaleTopology Y)
        ⟨_, (TwistedOver.isSheaf_iff_isSheaf_comp (varyingFieldQuasiEtaleTopology Y) F.obj).1
          F.property⟩)

set_option linter.checkUnivs false in
private theorem twistedPostcomposeHasPointwiseRightKanExtension
    (F : (TwistedOver varyingFieldQuasiEtale ρX)ᵒᵖ ⥤ M) :
    (Φ).op.HasPointwiseRightKanExtension F := fun V =>
  haveI := essentiallySmallSelf.{w} (TwistedOver varyingFieldQuasiEtale ρX)
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} (TwistedOver varyingFieldQuasiEtale ρY) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1) z, w} _⟩
  haveI := hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) z w}
    (StructuredArrow V (Φ).op) M
  inferInstance

/-- `sheafPullback` is the pushforward along the continuous twisted postcomposition. -/
def sheafPullbackIsoPushforward :
    letI := twistedQuasiEtalePostcompose_isContinuous hf ρX ρY hρ
    sheafPullback.{u, v, z, w} R hf ρX ρY hρ ≅ (Φ).sheafPushforwardContinuous M JX JY :=
  letI := twistedQuasiEtalePostcompose_isContinuous hf ρX ρY hρ
  NatIso.ofComponents (fun _ => ObjectProperty.isoMk _ (Iso.refl _))
    (fun _ => Sheaf.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The pullback of the constant sheaf of a module on the twisted site of `Y` is the
constant sheaf of that module on the twisted site of `X`, naturally in the module.
It is Mathlib's compatibility of pushforward along a continuous and cocontinuous
functor with sheafification, at constant presheaves. -/
def constantSheafPullbackIso :
    haveI := twistedHasSheafify.{u, v, z, w} R ρX
    haveI := twistedHasSheafify.{u, v, z, w} R ρY
    constantSheaf JY M ⋙ sheafPullback.{u, v, z, w} R hf ρX ρY hρ ≅ constantSheaf JX M :=
  haveI := twistedHasSheafify.{u, v, z, w} R ρX
  haveI := twistedHasSheafify.{u, v, z, w} R ρY
  letI := twistedQuasiEtalePostcompose_isContinuous hf ρX ρY hρ
  letI := twistedQuasiEtalePostcompose_isCocontinuous hf ρX ρY hρ
  haveI := twistedPostcomposeHasPointwiseRightKanExtension.{u, v, z, w} R hf ρX ρY hρ
  Functor.isoWhiskerLeft (constantSheaf JY M)
      (sheafPullbackIsoPushforward.{u, v, z, w} R hf ρX ρY hρ) ≪≫
    Functor.isoWhiskerLeft (Functor.const _)
      ((Φ).pushforwardContinuousSheafificationCompatibility M JX JY).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents (fun N => NatIso.ofComponents (fun _ => Iso.refl N)) :
        Functor.const _ ⋙ (Functor.whiskeringLeft _ _ M).obj (Φ).op ≅ Functor.const _)
      (presheafToSheaf JX M)

/-- After the unit of sheafification over `X`, the inverse of `constantSheafPullbackIso` at a
module `N` is the unit of sheafification over `Y` at the constant presheaf of `N`, restricted
along twisted postcomposition. -/
theorem toSheafify_constantSheafPullbackIso_inv_app_hom (N : M) :
    haveI := twistedHasSheafify.{u, v, z, w} R ρX
    haveI := twistedHasSheafify.{u, v, z, w} R ρY
    toSheafify JX ((Functor.const _).obj N) ≫
        ((constantSheafPullbackIso.{u, v, z, w} R hf ρX ρY hρ).inv.app N).hom =
      Functor.whiskerLeft (Φ).op (toSheafify JY ((Functor.const _).obj N)) := by
  have := twistedHasSheafify.{u, v, z, w} R ρX
  have := twistedHasSheafify.{u, v, z, w} R ρY
  let _ := twistedQuasiEtalePostcompose_isContinuous hf ρX ρY hρ
  let _ := twistedQuasiEtalePostcompose_isCocontinuous hf ρX ρY hρ
  have := twistedPostcomposeHasPointwiseRightKanExtension.{u, v, z, w} R hf ρX ρY hρ
  have key := (Φ).toSheafify_pullbackSheafificationCompatibility M JX JY
    ((Functor.const _).obj N)
  simp only [constantSheafPullbackIso, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Iso.symm_inv]
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom]
  have hτ : (NatIso.ofComponents (fun N : M => NatIso.ofComponents (fun _ => Iso.refl N)) :
      Functor.const _ ⋙ (Functor.whiskeringLeft _ _ M).obj (Φ).op ≅ Functor.const _).inv.app N =
        𝟙 ((Functor.const _).obj N) := by
    ext
    rfl
  erw [hτ, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.comp_id]
  exact key

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [refX : (semilinearCompactLiftSystem ρX).HasFiniteEquivariantRefinements JX]
  [refY : (semilinearCompactLiftSystem ρY).HasFiniteEquivariantRefinements JY]

include refX refY in
/-- The pullback of the constant smooth `G`-sheaf of a module on `Y` is the constant
smooth `G`-sheaf of that module on `X`, naturally in the module. -/
def discreteConstantSheafPullbackIso :
    (CS ρY) ⋙ gSheafPullback.{u, v, z, w} R hf ρX ρY hρ ≅ CS ρX :=
  Functor.fullyFaithfulCancelRight
    ((semilinearCompactLiftSystem ρX).discreteSheafInclusion M JX)
    (constantSheafPullbackIso.{u, v, z, w} R hf ρX ρY hρ)

include refX refY in
/-- The pullback map on smooth cohomology with constant coefficients: at a module
`N`, the map `Hᵠ(Y{G}, N) ⟶ Hᵠ(X{G}, N)` given by `smoothCohomologyPullback` at the
constant smooth sheaf of `N`, followed by `discreteConstantSheafPullbackIso`. -/
def constantSmoothCohomologyPullback (q : ℕ) :
    (CS ρY) ⋙ smoothCohomology.{u, v, z, w} ρY R q ⟶
      (CS ρX) ⋙ smoothCohomology.{u, v, z, w} ρX R q :=
  Functor.whiskerLeft (CS ρY) (smoothCohomologyPullback.{u, v, z, w} R hf ρX ρY hρ q) ≫
    (Functor.isoWhiskerRight (discreteConstantSheafPullbackIso.{u, v, z, w} R hf ρX ρY hρ)
      (smoothCohomology.{u, v, z, w} ρX R q)).hom

end Generic

section Coefficient

open CompleteUltrametricField
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale)

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
  (hc : CoefficientActionContinuityStatement.{u, v, z})
  (G : Type z) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* CoefficientAutomorphisms e)
  (hφ : ∀ a : L, Continuous fun g : G => coefficientFieldMap (φ g) a)
  (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  {X' X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory} (t : X' ⟶ X)
  (ht : etale ((localizedSaturationFunctor (K := K.carrier)).map t.hom))

set_option hygiene false in
local notation "ρE" Z => ((coefficientSemilinearExtension e hc G φ hφ).obj Z).obj.ρAut

variable
  [refX : (semilinearCompactLiftSystem (ρE X)).HasFiniteEquivariantRefinements
    (twistedTopology (ρE X) (varyingFieldQuasiEtaleTopology _))]
  [refX' : (semilinearCompactLiftSystem (ρE X')).HasFiniteEquivariantRefinements
    (twistedTopology (ρE X') (varyingFieldQuasiEtaleTopology _))]

include hE ht refX refX' in
/-- The pullback map on smooth cohomology with constant coefficients along an étale
map `t : X' ⟶ X` of Hausdorff spaces over `K`, after scalar extension along `e` with
the coefficient action of `G`. The arrow `coefficientSemilinearExtension.map t`
transfers quasi-étale test arrows (`quasiEtaleTransfer_coefficientSemilinearExtension_map`)
and intertwines the actions (`SemilinearGSpace.forget_map_comm`). -/
def coefficientConstantSmoothCohomologyPullback (q : ℕ) :
    (CS (ρE X)) ⋙ smoothCohomology.{u, v, z, w} (ρE X) R q ⟶
      (CS (ρE X')) ⋙ smoothCohomology.{u, v, z, w} (ρE X') R q :=
  constantSmoothCohomologyPullback.{u, v, z, w} R
    (quasiEtaleTransfer_coefficientSemilinearExtension_map e hc G φ hφ hE t ht)
    (ρE X') (ρE X)
    (SemilinearGSpace.forget_map_comm (f := (coefficientSemilinearExtension e hc G φ hφ).map t))
    (refX := refX') (refY := refX) q

end Coefficient

end Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback
