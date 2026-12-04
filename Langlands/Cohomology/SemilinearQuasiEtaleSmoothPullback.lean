import Langlands.Geometry.Analytic.VaryingFieldQuasiEtalePostcompose
import Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.Statement
import Langlands.Cohomology.ExactBaseChange
import Langlands.Sheaf.Equivariant.TwistedGodement

/-!
# Pullback maps on smooth semilinear quasi-étale cohomology

Let `f : X ⟶ Y` be an arrow of `SpaceOverField` with `hf : QuasiEtaleTransfer f`, and
let `G` act on `X` and `Y` through `ρX` and `ρY` with `f` equivariant. The module
`VaryingFieldQuasiEtalePostcompose` pulls smooth semilinear quasi-étale `G`-sheaves
back from `Y` to `X`. This module shows that the pullback of module sheaves is exact
and constructs the pullback maps

`smoothCohomology ρY R q ⟶ gSheafPullback R hf ρX ρY hρ ⋙ smoothCohomology ρX R q`

on the smooth cohomology of `SemilinearQuasiEtaleGlobalComparison`. The map is the
right derived transformation of restriction along the arrow `f` from the image of the
base object of `X` to the base object of `Y`, followed by the comparison of right
derived functors along the exact pullback from `ExactBaseChange`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic Langlands.Analytic.SpaceOverField
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver
open Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison

universe u v z w uSite vSite wCoeff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback

local instance : (varyingFieldQuasiEtale.{u, v}).ContainsIdentities where
  id_mem X := by
    have hid : fixedFieldMap (K := X.field) (𝟙 X.space) = 𝟙 X := by
      change (Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor (op X.field)).map
        (𝟙 X.space) = 𝟙 X
      exact (Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor
        (op X.field)).map_id X.space
    rw [← hid]
    exact varyingFieldEtale_le_quasiEtale _
      (varyingFieldEtale_fixedFieldMap _ (SaturatedAtlasPresentation.etale_of_isIso _))

private theorem moduleSheaf_enoughInjectives {C : Type uSite} [Category.{vSite} C]
    (R₀ : Type wCoeff) [CommRing R₀] [EssentiallySmall.{wCoeff} C]
    [LocallySmall.{wCoeff} C] (K : GrothendieckTopology C) :
    EnoughInjectives (Sheaf K (ModuleCat.{wCoeff} R₀)) :=
  haveI : ∀ Y : Cᵒᵖ, HasLimitsOfShape (StructuredArrow Y
      (equivSmallModel.{wCoeff} C).inverse.op) (ModuleCat.{wCoeff} R₀) :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{wCoeff} _ _
  haveI := hasSheafifyEssentiallySmallSite K (ModuleCat.{wCoeff} R₀)
  haveI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{wCoeff} K (ModuleCat.{wCoeff} R₀)
  IsGrothendieckAbelian.enoughInjectives

variable {G : Type z} [Group G] (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R

section Instances

variable {X : SpaceOverField.{u, v}} (ρ : G →* Aut X)

private theorem twistedHasSheafify :
    HasSheafify (twistedTopology ρ (varyingFieldQuasiEtaleTopology X)) M :=
  haveI := essentiallySmallSelf.{w} (TwistedOver varyingFieldQuasiEtale ρ)
  hasSheafifyEssentiallySmallSite _ M

private theorem twistedEnoughInjectives :
    EnoughInjectives (Sheaf (twistedTopology ρ (varyingFieldQuasiEtaleTopology X)) M) :=
  haveI := essentiallySmallSelf.{w} (TwistedOver varyingFieldQuasiEtale ρ)
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} (TwistedOver varyingFieldQuasiEtale ρ) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1) z, w} _⟩
  moduleSheaf_enoughInjectives R _

private theorem restrictionHasPointwiseRightKanExtension
    (F : (VaryingFieldQuasiEtaleSite X)ᵒᵖ ⥤ M) :
    (ι varyingFieldQuasiEtale ρ).op.HasPointwiseRightKanExtension F := fun Y =>
  haveI := essentiallySmallSelf.{max z w} (VaryingFieldQuasiEtaleSite X)
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} (TwistedOver varyingFieldQuasiEtale ρ) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1) z, w} _⟩
  haveI := hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) z w}
    (StructuredArrow Y (ι varyingFieldQuasiEtale ρ).op) M
  inferInstance

end Instances

variable {X Y : SpaceOverField.{u, v}} {f : X ⟶ Y} (hf : QuasiEtaleTransfer f)

set_option linter.checkUnivs false in
private theorem postcomposeHasPointwiseRightKanExtension
    (F : (VaryingFieldQuasiEtaleSite X)ᵒᵖ ⥤ M) :
    (quasiEtalePostcompose hf).op.HasPointwiseRightKanExtension F := fun V =>
  haveI := essentiallySmallSelf.{max z w} (VaryingFieldQuasiEtaleSite X)
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} (VaryingFieldQuasiEtaleSite Y) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1), max z w, max (u + 1) (v + 1)} _⟩
  haveI := hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) z w}
    (StructuredArrow V (quasiEtalePostcompose hf).op) M
  inferInstance

variable (ρX : G →* Aut X) (ρY : G →* Aut Y)
  (hρ : ∀ g : G, (ρX g).asIso.hom ≫ f = f ≫ (ρY g).asIso.hom)

section SheafPullback

/-- `twistedQuasiEtaleSheafPullback` on module sheaves, with its source and target
written with `twistedTopology`. -/
abbrev sheafPullback :
    Sheaf (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y)) M ⥤
      Sheaf (twistedTopology ρX (varyingFieldQuasiEtaleTopology X)) M :=
  twistedQuasiEtaleSheafPullback hf ρX ρY hρ M

set_option hygiene false in
local notation "T'" => sheafPullback.{u, v, z, w} R hf ρX ρY hρ

/-- The sheaf pullback is additive: it is precomposition on presheaves. -/
instance sheafPullback_additive : (T').Additive where
  map_add := by
    intro F F' a b
    apply Sheaf.hom_ext
    rfl

/-- The sheaf pullback preserves finite limits, since it is precomposition on presheaves. -/
instance sheafPullback_preservesFiniteLimits : PreservesFiniteLimits (T') := by
  let P := sheafToPresheaf (varyingFieldTwistedQuasiEtaleTopology ρX) M
  have : PreservesFiniteLimits ((T') ⋙ P) := by
    change PreservesFiniteLimits (sheafToPresheaf (varyingFieldTwistedQuasiEtaleTopology ρY) M ⋙
      (Functor.whiskeringLeft _ _ M).obj (twistedQuasiEtalePostcompose hf ρX ρY hρ).op)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (T') P

/-- The sheaf pullback preserves finite colimits. After restriction to the
untwisted site it is the pushforward along the continuous and cocontinuous
postcomposition functor, a left adjoint; restriction from the twisted site
preserves finite colimits and is faithful, hence reflects them. -/
instance sheafPullback_preservesFiniteColimits : PreservesFiniteColimits (T') := by
  have := twistedHasSheafify.{u, v, z, w} R ρX
  have := twistedHasSheafify.{u, v, z, w} R ρY
  have := restrictionHasPointwiseRightKanExtension.{u, v, z, w} R ρX
  have := restrictionHasPointwiseRightKanExtension.{u, v, z, w} R ρY
  have := postcomposeHasPointwiseRightKanExtension.{u, v, z, w} R hf
  let resX := restriction ρX (varyingFieldQuasiEtaleTopology X) M
  let resY := restriction ρY (varyingFieldQuasiEtaleTopology Y) M
  let P := (quasiEtalePostcompose hf).sheafPushforwardContinuous M
    (varyingFieldQuasiEtaleTopology X) (varyingFieldQuasiEtaleTopology Y)
  have hresX : PreservesColimitsOfSize.{0, 0} resX :=
    (restrictionAdjunction ρX (varyingFieldQuasiEtaleTopology X) M).leftAdjoint_preservesColimits
  have hresY : PreservesColimitsOfSize.{0, 0} resY :=
    (restrictionAdjunction ρY (varyingFieldQuasiEtaleTopology Y) M).leftAdjoint_preservesColimits
  have hP : PreservesColimitsOfSize.{0, 0} P :=
    ((quasiEtalePostcompose hf).sheafAdjunctionCocontinuous M (varyingFieldQuasiEtaleTopology X)
      (varyingFieldQuasiEtaleTopology Y)).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits ((T') ⋙ resX) :=
    preservesFiniteColimits_of_natIso
      (twistedQuasiEtaleSheafPullbackRestrictionIso hf ρX ρY hρ M).symm
  have : ReflectsFiniteColimits resX :=
    { reflects := fun _ _ _ => reflectsColimitsOfShape_of_reflectsIsomorphisms }
  exact preservesFiniteColimits_of_reflects_of_preserves (T') resX

end SheafPullback

section Sections

/-- The arrow `f` from the image of the base object of `X` to the base object of
`Y`, with trivial twist. -/
def basePullbackHom :
    (twistedQuasiEtalePostcompose hf ρX ρY hρ).obj (base varyingFieldQuasiEtale ρX) ⟶
      base varyingFieldQuasiEtale ρY :=
  (TwistedOver.ι varyingFieldQuasiEtale ρY).map
    (MorphismProperty.Over.homMk f ((Category.comp_id f).trans (Category.id_comp f).symm) :
      (quasiEtalePostcompose hf).obj (base varyingFieldQuasiEtale ρX).obj ⟶
        (base varyingFieldQuasiEtale ρY).obj)

/-- The twist of `basePullbackHom` is trivial. -/
@[simp]
theorem basePullbackHom_twist :
    Hom.twist (basePullbackHom hf ρX ρY hρ) = 1 := rfl

/-- The underlying arrow of `basePullbackHom` is `f`. -/
@[simp]
theorem basePullbackHom_left :
    Hom.left (basePullbackHom hf ρX ρY hρ) = f := rfl

/-- The image of the action of `g` on the base of `X`, followed by `f`, is `f`
followed by the action of `g` on the base of `Y`. -/
theorem twistedQuasiEtalePostcompose_map_baseEndo_comp (g : G) :
    (twistedQuasiEtalePostcompose hf ρX ρY hρ).map (baseEndo g) ≫ basePullbackHom hf ρX ρY hρ =
      basePullbackHom hf ρX ρY hρ ≫ baseEndo g :=
  TwistedOver.hom_ext ((one_mul g).trans (mul_one g).symm) (hρ g)

/-- Restriction along `basePullbackHom` from the global sections of a sheaf on the
twisted site of `Y` to the global sections of its pullback, as a morphism of
representations of `G`. -/
def globalSectionsRepPullback :
    sheafGlobalSectionsRep.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology Y) R
        (ρ := ρY) ⟶
      sheafPullback.{u, v, z, w} R hf ρX ρY hρ ⋙
        sheafGlobalSectionsRep.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X) R
            (ρ := ρX) where
  app F := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (F.obj.map (basePullbackHom hf ρX ρY hρ).op).hom fun g s => by
      have key : F.obj.map (baseEndo (P := varyingFieldQuasiEtale) (ρ := ρY) g⁻¹).op ≫
          F.obj.map (basePullbackHom hf ρX ρY hρ).op =
          F.obj.map (basePullbackHom hf ρX ρY hρ).op ≫
            F.obj.map ((twistedQuasiEtalePostcompose hf ρX ρY hρ).map (baseEndo g⁻¹)).op :=
        (F.obj.map_comp _ _).symm.trans
          ((congrArg (fun k => F.obj.map k.op)
            (twistedQuasiEtalePostcompose_map_baseEndo_comp hf ρX ρY hρ g⁻¹).symm).trans
            (F.obj.map_comp _ _))
      exact congrArg (fun φ => ModuleCat.Hom.hom φ s) key)
  naturality F F' φ := by
    ext s
    exact (NatTrans.naturality_apply φ.hom (basePullbackHom hf ρX ρY hρ).op s).symm

/-- On sections, `globalSectionsRepPullback` is restriction along `basePullbackHom`. -/
theorem globalSectionsRepPullback_app_hom_apply
    (F : Sheaf (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y)) M)
    (s : F.obj.obj (op (base varyingFieldQuasiEtale ρY))) :
    ((globalSectionsRepPullback.{u, v, z, w} R hf ρX ρY hρ).app F).hom s =
      (F.obj.map (basePullbackHom hf ρX ρY hρ).op).hom s := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The smooth part of `globalSectionsRepPullback`, from the model's smooth global
sections `sheafGlobalSectionsSmooth` over `Y` (the smooth vectors of the sections at the
twisted base) to those of the pullback over `X`. -/
def smoothGlobalSectionsPullback :
    sheafGlobalSectionsSmooth.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology Y) R
        (ρ := ρY) ⟶
      sheafPullback.{u, v, z, w} R hf ρX ρY hρ ⋙
        sheafGlobalSectionsSmooth.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X) R
            (ρ := ρX) :=
  Functor.whiskerRight (globalSectionsRepPullback.{u, v, z, w} R hf ρX ρY hρ)
    (SmoothRep.smoothPartFunctor.{max (u + 1) (v + 1) z w, z, max (u + 1) (v + 1) z w} R G)

end Sections

section Smooth

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- `semilinearQuasiEtaleGSheafPullback` on smooth `G`-sheaves of modules, with
its source and target written with `twistedTopology`. -/
abbrev gSheafPullback :
    (semilinearCompactLiftSystem ρY).DiscreteSheaf M
        (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y)) ⥤
      (semilinearCompactLiftSystem ρX).DiscreteSheaf M
        (twistedTopology ρX (varyingFieldQuasiEtaleTopology X)) :=
  semilinearQuasiEtaleGSheafPullback hf ρX ρY hρ M

set_option hygiene false in
local notation "T" => gSheafPullback.{u, v, z, w} R hf ρX ρY hρ

set_option hygiene false in
local notation "ιSX" => (semilinearCompactLiftSystem ρX).discreteSheafInclusion M
  (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))

set_option hygiene false in
local notation "ιSY" => (semilinearCompactLiftSystem ρY).discreteSheafInclusion M
  (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))

/-- The pullback of smooth `G`-sheaves is additive. -/
instance gSheafPullback_additive : (T).Additive :=
  have : ((T) ⋙ ιSX).Additive :=
    inferInstanceAs (ιSY ⋙ sheafPullback.{u, v, z, w} R hf ρX ρY hρ).Additive
  Functor.additive_of_comp_faithful _ ιSX

variable [refX : (semilinearCompactLiftSystem ρX).HasFiniteEquivariantRefinements
    (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))]
  [refY : (semilinearCompactLiftSystem ρY).HasFiniteEquivariantRefinements
    (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))]

include refX refY in
/-- The pullback of smooth `G`-sheaves preserves finite limits. -/
instance gSheafPullback_preservesFiniteLimits : PreservesFiniteLimits (T) := by
  have := twistedHasSheafify.{u, v, z, w} R ρX
  have := twistedHasSheafify.{u, v, z, w} R ρY
  have : PreservesFiniteLimits ((T) ⋙ ιSX) :=
    inferInstanceAs (PreservesFiniteLimits (ιSY ⋙ sheafPullback.{u, v, z, w} R hf ρX ρY hρ))
  exact preservesFiniteLimits_of_reflects_of_preserves (T) ιSX

include refX refY in
/-- The pullback of smooth `G`-sheaves preserves finite colimits. -/
instance gSheafPullback_preservesFiniteColimits : PreservesFiniteColimits (T) := by
  have := twistedHasSheafify.{u, v, z, w} R ρX
  have := twistedHasSheafify.{u, v, z, w} R ρY
  have : PreservesFiniteColimits ((T) ⋙ ιSX) :=
    inferInstanceAs
      (PreservesFiniteColimits (ιSY ⋙ sheafPullback.{u, v, z, w} R hf ρX ρY hρ))
  exact preservesFiniteColimits_of_reflects_of_preserves (T) ιSX

variable (ρ : G →* Aut X) in
private abbrev smoothAbelian
    [refinements : (semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements
      (twistedTopology ρ (varyingFieldQuasiEtaleTopology X))] :
    Abelian ((semilinearCompactLiftSystem ρ).DiscreteSheaf M
      (twistedTopology ρ (varyingFieldQuasiEtaleTopology X))) :=
  @discreteSheaf_abelian (TwistedOver varyingFieldQuasiEtale ρ) inferInstance G inferInstance
    inferInstance R inferInstance (semilinearCompactLiftSystem ρ)
    (twistedTopology ρ (varyingFieldQuasiEtaleTopology X)) refinements
    (twistedHasSheafify.{u, v, z, w} R ρ)

variable (ρ : G →* Aut X) in
omit [IsTopologicalGroup G] in
private theorem smoothEnoughInjectives
    [refinements : (semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements
      (twistedTopology ρ (varyingFieldQuasiEtaleTopology X))] :
    EnoughInjectives ((semilinearCompactLiftSystem ρ).DiscreteSheaf M
      (twistedTopology ρ (varyingFieldQuasiEtaleTopology X))) :=
  @discreteSheaf_enoughInjectives (TwistedOver varyingFieldQuasiEtale ρ) inferInstance G
    inferInstance inferInstance R inferInstance (semilinearCompactLiftSystem ρ)
    (twistedTopology ρ (varyingFieldQuasiEtaleTopology X)) refinements
    (twistedHasSheafify.{u, v, z, w} R ρ)
    (twistedEnoughInjectives.{u, v, z, w} R ρ)

/-- Restriction along `basePullbackHom` on smooth global sections of smooth
`G`-sheaves: a natural transformation from smooth global sections over `Y` to
the pullback followed by smooth global sections over `X`. -/
def exactGlobalSectionsPullback :
    exactGlobalSections.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology Y) R ιSY ⟶
      (T) ⋙
        exactGlobalSections.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X) R ιSX :=
  Functor.whiskerLeft ιSY (smoothGlobalSectionsPullback.{u, v, z, w} R hf ρX ρY hρ)

/-- The pullback map on smooth semilinear quasi-étale cohomology along an
equivariant arrow `f : X ⟶ Y`: the right derived transformation of
`exactGlobalSectionsPullback`, followed by the comparison
`Rᵠ(T ⋙ Γ_X) ⟶ T ⋙ Rᵠ Γ_X` for the exact pullback `T`. -/
def smoothCohomologyPullback (q : ℕ) :
    smoothCohomology.{u, v, z, w} ρY R q ⟶ (T) ⋙ smoothCohomology.{u, v, z, w} ρX R q :=
  letI : Abelian ((semilinearCompactLiftSystem ρX).DiscreteSheaf M
      (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))) := smoothAbelian.{u, v, z, w} R ρX
  letI : Abelian ((semilinearCompactLiftSystem ρY).DiscreteSheaf M
      (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))) := smoothAbelian.{u, v, z, w} R ρY
  haveI := smoothEnoughInjectives.{u, v, z, w} R ρX
  haveI := smoothEnoughInjectives.{u, v, z, w} R ρY
  haveI := twistedHasSheafify.{u, v, z, w} R ρX
  haveI := twistedHasSheafify.{u, v, z, w} R ρY
  NatTrans.rightDerived (exactGlobalSectionsPullback.{u, v, z, w} R hf ρX ρY hρ) q ≫
    ExactBaseChange.compComparisonNatTrans (T)
      (exactGlobalSections.{max (u + 1) (v + 1) z w} (varyingFieldQuasiEtaleTopology X) R ιSX) q

end Smooth

end Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback
