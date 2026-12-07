import Langlands.Shimura.PEL.HarrisKottwitzPlaceModelNaturality
import Langlands.Shimura.Coefficients.EtaleTorsorPullbackSquare

/-! # Torsors on geometric special fibres of place models

Let `v` be a finite place of a number field `F` with valuation ring `O`, and let
`Φ : Y ⟶ X` be a morphism of schemes over `Spec O`. The induced map of geometric special
fibres `placeGeometricSpecialFibreMap` is the base change of `Φ` along the projection of the
geometric special fibre of `X` (`placeGeometricSpecialFibreMap_isPullback`). Hence an action
of a group `Γ` on an étale `X`-scheme `Y` restricts to an action on the geometric special fibre
of `Y` over that of `X` (`placeSpecialAction`), and a finite geometric torsor restricts to one
(`placeSpecialAction_isFiniteGeometricTorsor`). See `HarrisKottwitzPlaceSpecialTorsor.md`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsDedekindDomain IsLocalRing Langlands.Global Langlands.Shimura.Coefficients
open Langlands.Shimura.DecompositionGroupAction Langlands.Cohomology.EtaleSmoothProperInertia

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "A" => localClosureIntegers v
local notation "tA" => Spec.map (CommRingCat.ofHom (valuationSubringToLocalClosureIntegers v))
local notation "ts" => Spec.map (CommRingCat.ofHom (residue A))

variable {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of O)) (fY : Y ⟶ Spec (.of O))
  (Φ : Y ⟶ X) (hΦ : Φ ≫ fX = fY)

/-- The base change of a morphism of place models to the strictly henselian trait is the base
change of the morphism along the projection of the target. -/
theorem placeStrictModelMap_isPullback :
    IsPullback (placeStrictModelMap v fX fY Φ hΦ) (pullback.fst fY tA) (pullback.fst fX tA) Φ := by
  refine IsPullback.of_right ?_ (placeStrictModelMap_fst v fX fY Φ hΦ)
    (IsPullback.of_hasPullback fX tA).flip
  rw [placeStrictModelMap_snd]
  subst hΦ
  exact (IsPullback.of_hasPullback (Φ ≫ fX) tA).flip

/-- The map of geometric special fibres is the base change of the map of strictly henselian
base changes. -/
theorem placeGeometricSpecialFibreMap_isPullback_strict :
    IsPullback (placeGeometricSpecialFibreMap v fX fY Φ hΦ)
      (pullback.fst (pullback.snd fY tA) ts) (pullback.fst (pullback.snd fX tA) ts)
      (placeStrictModelMap v fX fY Φ hΦ) := by
  refine IsPullback.of_right ?_ (placeGeometricSpecialFibreMap_fst v fX fY Φ hΦ)
    (IsPullback.of_hasPullback (pullback.snd fX tA) ts).flip
  rw [placeGeometricSpecialFibreMap_snd, placeStrictModelMap_snd]
  exact (IsPullback.of_hasPullback (pullback.snd fY tA) ts).flip

/-- **The geometric special fibre square is a pullback.** The geometric special fibre of `Y`
is the base change of `Φ : Y ⟶ X` along the projection of the geometric special fibre of `X`
to `X`. -/
theorem placeGeometricSpecialFibreMap_isPullback :
    IsPullback (placeGeometricSpecialProjection v fY) (placeGeometricSpecialFibreMap v fX fY Φ hΦ)
      Φ (placeGeometricSpecialProjection v fX) :=
  ((placeGeometricSpecialFibreMap_isPullback_strict v fX fY Φ hΦ).paste_vert
    (placeStrictModelMap_isPullback v fX fY Φ hΦ)).flip

/-- Maps of geometric special fibres compose like the morphisms of models. -/
@[reassoc]
theorem placeGeometricSpecialFibreMap_comp {Z : Scheme.{u}} (fZ : Z ⟶ Spec (.of O))
    (Ψ : Z ⟶ Y) (hΨ : Ψ ≫ fY = fZ) (Θ : Z ⟶ X) (hΘ : Θ ≫ fX = fZ) (hΨΦ : Ψ ≫ Φ = Θ) :
    placeGeometricSpecialFibreMap v fY fZ Ψ hΨ ≫ placeGeometricSpecialFibreMap v fX fY Φ hΦ =
      placeGeometricSpecialFibreMap v fX fZ Θ hΘ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, placeGeometricSpecialFibreMap_fst,
      placeGeometricSpecialFibreMap_fst_assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, placeStrictModelMap_fst, placeStrictModelMap_fst_assoc, hΨΦ]
    · simp only [Category.assoc, placeStrictModelMap_snd]
  · simp only [Category.assoc, placeGeometricSpecialFibreMap_snd]

variable {Γ : Type u} [Group Γ] (Q : Action X.Etale Γ) (fQ : Q.V.left ⟶ Spec (.of O))
  (hY : Q.V.hom ≫ fX = fQ)

include hY in
/-- A deck transformation of `Q` is a morphism over `Spec O`. -/
theorem deck_comp_structure (g : Γ) : (Q.ρ g).asHom.left ≫ fQ = fQ := by
  rw [← hY, ← Category.assoc, MorphismProperty.Over.w]

/-- **The action on the geometric special fibre.** For an action `Q` of `Γ` on an étale
scheme over `X`, where `X` and the total scheme `Y` lie over `Spec O`, the maps of geometric
special fibres induced by the deck transformations form an action of `Γ` on the geometric
special fibre of `Y` over that of `X`. -/
def placeSpecialAction : Action (placeGeometricSpecialFibre v fX).Etale Γ :=
  pullbackSquareAction Q (placeGeometricSpecialFibreMap_isPullback v fX fQ Q.V.hom hY)
    (fun g => placeGeometricSpecialFibreMap v fQ fQ (Q.ρ g).asHom.left
      (deck_comp_structure v fX Q fQ hY g))
    (fun _ => placeGeometricSpecialFibreMap_comp v fX fQ Q.V.hom hY fQ _ _ _ hY
      (MorphismProperty.Over.w _))
    (fun _ => placeGeometricSpecialFibreMap_over v fQ fQ _ _)

@[simp] theorem placeSpecialAction_V_left :
    (placeSpecialAction v fX Q fQ hY).V.left = placeGeometricSpecialFibre v fQ := rfl

@[simp] theorem placeSpecialAction_V_hom :
    (placeSpecialAction v fX Q fQ hY).V.hom =
      placeGeometricSpecialFibreMap v fX fQ Q.V.hom hY := rfl

@[simp] theorem placeSpecialAction_ρ_left (g : Γ) :
    ((placeSpecialAction v fX Q fQ hY).ρ g).asHom.left =
      placeGeometricSpecialFibreMap v fQ fQ (Q.ρ g).asHom.left
        (deck_comp_structure v fX Q fQ hY g) := rfl

/-- **Torsors restrict to geometric special fibres.** If `Q` is a finite geometric
`Γ`-torsor over `X`, then `placeSpecialAction` is a finite geometric `Γ`-torsor over the
geometric special fibre of `X`. -/
theorem placeSpecialAction_isFiniteGeometricTorsor (hQ : IsFiniteGeometricTorsor X Q) :
    IsFiniteGeometricTorsor (placeGeometricSpecialFibre v fX) (placeSpecialAction v fX Q fQ hY) :=
  pullbackSquareAction_isFiniteGeometricTorsor Q _ _ _ _ hQ

end Langlands.Shimura.PEL.HarrisKottwitz
