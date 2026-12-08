import Langlands.Shimura.PEL.HarrisKottwitzSpecialFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzPlaceSpecialTorsor

/-! # Maps of closed and geometric special fibres of place models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "t₀" => Spec.map (CommRingCat.ofHom (residue O))

variable {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of O)) (fY : Y ⟶ Spec (.of O))
  (Φ : Y ⟶ X) (hΦ : Φ ≫ fX = fY)

/-- The map of closed fibres of a morphism over the place trait. -/
def placeClosedFibreMap : placeClosedFibre v fY ⟶ placeClosedFibre v fX :=
  pullback.lift (pullback.fst fY t₀ ≫ Φ) (pullback.snd fY t₀) (by
    rw [Category.assoc, hΦ, pullback.condition])

@[reassoc (attr := simp)]
theorem placeClosedFibreMap_fst :
    placeClosedFibreMap v fX fY Φ hΦ ≫ pullback.fst fX t₀ =
      pullback.fst fY t₀ ≫ Φ := by
  simp [placeClosedFibreMap]

@[reassoc (attr := simp)]
theorem placeClosedFibreMap_structure :
    placeClosedFibreMap v fX fY Φ hΦ ≫ placeClosedFibreStructure v fX =
      placeClosedFibreStructure v fY := by
  simp [placeClosedFibreMap, placeClosedFibreStructure]

/-- The map on closed fibres is a base change of the map of place models. -/
theorem placeClosedFibreMap_isPullback :
    IsPullback (pullback.fst fY t₀) (placeClosedFibreMap v fX fY Φ hΦ) Φ
      (pullback.fst fX t₀) := by
  apply IsPullback.flip
  refine IsPullback.of_right ?_ (placeClosedFibreMap_fst v fX fY Φ hΦ)
    (IsPullback.of_hasPullback fX t₀).flip
  rw [placeClosedFibreMap_structure, hΦ]
  exact (IsPullback.of_hasPullback fY t₀).flip

/-- The projection to the closed fibre commutes with maps of place models. -/
@[reassoc]
theorem placeGeometricSpecialFibreMap_closed :
    placeGeometricSpecialFibreMap v fX fY Φ hΦ ≫ placeGeometricSpecialToClosedFibre v fX =
      placeGeometricSpecialToClosedFibre v fY ≫ placeClosedFibreMap v fX fY Φ hΦ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, placeGeometricSpecialToClosedFibre_fst,
      placeClosedFibreMap_fst, placeGeometricSpecialFibreMap_over,
      placeGeometricSpecialToClosedFibre_fst_assoc]
  · change (_ ≫ _) ≫ placeClosedFibreStructure v fX =
      (_ ≫ _) ≫ placeClosedFibreStructure v fX
    simp only [Category.assoc, placeClosedFibreMap_structure,
      placeGeometricSpecialToClosedFibre_snd]
    exact placeGeometricSpecialFibreMap_snd_assoc v fX fY Φ hΦ _

/-- The map on geometric special fibres is a base change of the map of closed fibres. -/
theorem placeGeometricSpecialFibreMap_closed_isPullback :
    IsPullback (placeGeometricSpecialToClosedFibre v fY)
      (placeGeometricSpecialFibreMap v fX fY Φ hΦ) (placeClosedFibreMap v fX fY Φ hΦ)
      (placeGeometricSpecialToClosedFibre v fX) := by
  apply IsPullback.flip
  refine IsPullback.of_bot ?_ (placeGeometricSpecialFibreMap_closed v fX fY Φ hΦ)
    (placeClosedFibreMap_isPullback v fX fY Φ hΦ).flip
  simpa only [placeGeometricSpecialToClosedFibre_fst] using
    (placeGeometricSpecialFibreMap_isPullback v fX fY Φ hΦ).flip

theorem placeClosedFibre_smooth [Smooth fX] : Smooth (placeClosedFibreStructure v fX) :=
  MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback fX t₀)
    inferInstance

theorem placeClosedFibre_proper [IsProper fX] : IsProper (placeClosedFibreStructure v fX) :=
  MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback fX t₀)
    inferInstance

theorem placeClosedFibreMap_finite [IsFinite Φ] :
    IsFinite (placeClosedFibreMap v fX fY Φ hΦ) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (placeClosedFibreMap_isPullback v fX fY Φ hΦ)
    inferInstance

theorem placeClosedFibreMap_etale [Etale Φ] :
    Etale (placeClosedFibreMap v fX fY Φ hΦ) :=
  MorphismProperty.of_isPullback (P := @Etale) (placeClosedFibreMap_isPullback v fX fY Φ hΦ)
    inferInstance

theorem placeClosedFibreMap_proper [IsProper Φ] :
    IsProper (placeClosedFibreMap v fX fY Φ hΦ) :=
  MorphismProperty.of_isPullback (P := @IsProper) (placeClosedFibreMap_isPullback v fX fY Φ hΦ)
    inferInstance

end Langlands.Shimura.PEL.HarrisKottwitz
