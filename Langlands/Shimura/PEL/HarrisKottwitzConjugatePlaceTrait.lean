import Langlands.Shimura.PEL.HarrisKottwitzConjugateTrait
import Langlands.Shimura.PEL.HarrisKottwitzPointCountGeometry

/-! # Conjugation of the local traits in the Harris point count -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open IsDedekindDomain NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false
set_option hygiene false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E F : Type} [Field E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove F (rationalPrimePlace p))

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
local notation "Oᵥ" => CMIntegralTraitRing v.1
local notation "O𝑤" => CMIntegralTraitRing (w).1
local notation "c" => integerConjugation E F
local notation "Sp" => Algebra.algebraMapSubmonoid (𝓞 F) (Ideal.span {(p : ℤ)}).primeCompl
local notation "B" => PrimeLocalRingOfIntegers F p

set_option hygiene false in
local instance placeConjLiesOver : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2

private theorem conjugation_map_primeCompl : v.1.asIdeal.primeCompl.map (c).toMonoidHom =
    (w).1.asIdeal.primeCompl := by
  have h : (w).1.asIdeal.primeCompl.comap (c).toMonoidHom = v.1.asIdeal.primeCompl := by
    ext x
    change c x ∉ (w).1.asIdeal ↔ x ∉ v.1.asIdeal
    rw [mem_placeConj, integerConjugation_involutive]
  rw [← h]
  exact Submonoid.map_comap_eq_of_surjective (f := (c).toMonoidHom) (c).surjective _

variable (E) in
/-- Integer conjugation induces the isomorphism of local rings at conjugate places. -/
def cmConjugatePlaceTraitRingEquiv : Oᵥ ≃+* O𝑤 :=
  IsLocalization.ringEquivOfRingEquiv Oᵥ O𝑤 c (conjugation_map_primeCompl (E := E) v)

local notation "ε" => cmConjugatePlaceTraitRingEquiv E v

variable (E) in
/-- The isomorphism of traits from the rational comparison place to the PEL place. -/
def cmConjugatePlaceTraitIso : Spec (.of O𝑤) ≅ Spec (.of Oᵥ) :=
  Scheme.Spec.mapIso (ε).toCommRingCatIso.op

local notation "e" => cmConjugatePlaceTraitIso E v

/-- The trait with conjugated base map factors through the PEL trait at the conjugate place. -/
@[reassoc]
theorem cmConjugatePlaceTraitIso_hom_base :
    (e).hom ≫ traitToPrimeLocal v = cmConjugateTraitPoint (E := E) p (w).1 := by
  unfold cmConjugatePlaceTraitIso traitToPrimeLocal cmConjugateTraitPoint cmPrimeLocalTraitPoint
    cmPrimeLocalConjugationMap
  change Spec.map (CommRingCat.ofHom (ε).toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext Sp
  ext x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    primeLocalToTrait, cmPrimeLocalConjugation, cmPrimeLocalToTrait, IsLocalization.lift_eq]
  exact congrArg (fun y : O𝑤 => (y : F))
    (IsLocalization.ringEquivOfRingEquiv_eq (S := Oᵥ) (Q := O𝑤)
      (conjugation_map_primeCompl (E := E) v) x)

variable (E) in
/-- The residue field comparison induced by the local ring isomorphism. -/
def cmConjugatePlaceResidueIso :
    Spec (.of (IsLocalRing.ResidueField O𝑤)) ≅ Spec (.of (IsLocalRing.ResidueField Oᵥ)) :=
  Scheme.Spec.mapIso (IsLocalRing.ResidueField.mapEquiv ε).toCommRingCatIso.op

/-- The isomorphism of local traits carries the canonical closed point to the closed point. -/
@[reassoc]
theorem cmConjugatePlaceResidueIso_hom_closed :
    (cmConjugatePlaceResidueIso E v).hom ≫ cmIntegralTraitClosedMap v.1 =
      cmIntegralTraitClosedMap (w).1 ≫ (e).hom := by
  let _ : IsLocalHom (ε).toRingHom := isLocalHom_toRingHom (ε)
  unfold cmConjugatePlaceResidueIso cmConjugatePlaceTraitIso cmIntegralTraitClosedMap
  change Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (ε).toRingHom)) ≫ _ =
    _ ≫ Spec.map (CommRingCat.ofHom (ε).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (IsLocalRing.ResidueField.map_comp_residue (ε).toRingHom)

local notation "conj" => cmConjugateTraitBaseChange (E := E) p (w).1
local notation "direct" => Over.pullback (traitToPrimeLocal v)

variable (E) in
/-- Comparison of the two trait models, natural in the original prime-local scheme. -/
def cmConjugatePlaceModelIso : (conj ⋙ Over.forget _) ≅ (direct ⋙ Over.forget _) :=
  NatIso.ofComponents (fun S₀ => by
    change pullback S₀.hom (cmConjugateTraitPoint (E := E) p (w).1) ≅
      pullback S₀.hom (traitToPrimeLocal v)
    exact asIso (pullback.map _ _ _ _ (𝟙 _) (e).hom (𝟙 _) (by simp)
      ((Category.comp_id _).trans (cmConjugatePlaceTraitIso_hom_base (E := E) v).symm)))
    (by
      intro X Y f
      apply pullback.hom_ext <;>
        simp only [Functor.comp_map, Over.forget_map, cmConjugateTraitBaseChange,
          Over.pullback_map_left, id_eq, asIso_hom, pullback.map, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.comp_id])

/-- The model comparison is over the conjugation isomorphism of the two traits. -/
@[reassoc]
theorem cmConjugatePlaceModelIso_hom_over (S₀ : Over (Spec (.of B))) :
    ((cmConjugatePlaceModelIso E v).app S₀).hom ≫ ((direct).obj S₀).hom =
      ((conj).obj S₀).hom ≫ (e).hom :=
  pullback.lift_snd _ _ _

variable (E) in
/-- The comparison induces an isomorphism of the closed fibres over the residue field comparison. -/
def cmConjugatePlaceClosedModelIso (S₀ : Over (Spec (.of B))) :
    placeClosedFibre (w).1 ((conj).obj S₀).hom ≅ placeClosedFibre v.1 ((direct).obj S₀).hom :=
  asIso (pullback.map _ _ _ _ ((cmConjugatePlaceModelIso E v).app S₀).hom
    (cmConjugatePlaceResidueIso E v).hom (e).hom
    (cmConjugatePlaceModelIso_hom_over (E := E) v S₀).symm
    (cmConjugatePlaceResidueIso_hom_closed (E := E) v).symm)

@[reassoc]
theorem cmConjugatePlaceClosedModelIso_hom_fst (S₀ : Over (Spec (.of B))) :
    (cmConjugatePlaceClosedModelIso E v S₀).hom ≫ pullback.fst ((direct).obj S₀).hom
        (cmIntegralTraitClosedMap v.1) =
      pullback.fst ((conj).obj S₀).hom (cmIntegralTraitClosedMap (w).1) ≫
        ((cmConjugatePlaceModelIso E v).app S₀).hom :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem cmConjugatePlaceClosedModelIso_hom_snd (S₀ : Over (Spec (.of B))) :
    (cmConjugatePlaceClosedModelIso E v S₀).hom ≫ placeClosedFibreStructure v.1 ((direct).obj S₀).hom =
      placeClosedFibreStructure (w).1 ((conj).obj S₀).hom ≫ (cmConjugatePlaceResidueIso E v).hom :=
  pullback.lift_snd _ _ _

/-- The closed-fibre comparison commutes with the maps induced by the original models. -/
@[reassoc]
theorem cmConjugatePlaceClosedModelIso_hom_naturality {X Y : Over (Spec (.of B))} (f : X ⟶ Y) :
    closedLevelMap (w) ((conj).map f) ≫ (cmConjugatePlaceClosedModelIso E v Y).hom =
      (cmConjugatePlaceClosedModelIso E v X).hom ≫ closedLevelMap v ((direct).map f) := by
  apply pullback.hom_ext
  · change _ ≫ pullback.fst ((direct).obj Y).hom (cmIntegralTraitClosedMap v.1) =
      _ ≫ pullback.fst ((direct).obj Y).hom (cmIntegralTraitClosedMap v.1)
    simp only [Category.assoc, cmConjugatePlaceClosedModelIso_hom_fst,
      closedLevelMap_fst, cmConjugatePlaceClosedModelIso_hom_fst_assoc]
    rw [← Category.assoc (closedLevelMap (w) ((conj).map f)),
      closedLevelMap_fst (w) ((conj).map f), Category.assoc]
    change pullback.fst ((conj).obj X).hom (cmIntegralTraitClosedMap (w).1) ≫
        (conj ⋙ Over.forget _).map f ≫ (cmConjugatePlaceModelIso E v).hom.app Y =
      pullback.fst ((conj).obj X).hom (cmIntegralTraitClosedMap (w).1) ≫
        (cmConjugatePlaceModelIso E v).hom.app X ≫ (direct ⋙ Over.forget _).map f
    exact congrArg (pullback.fst ((conj).obj X).hom (cmIntegralTraitClosedMap (w).1) ≫ ·)
      ((cmConjugatePlaceModelIso E v).hom.naturality f)
  · change _ ≫ placeClosedFibreStructure v.1 ((direct).obj Y).hom =
      _ ≫ placeClosedFibreStructure v.1 ((direct).obj Y).hom
    simp only [Category.assoc, cmConjugatePlaceClosedModelIso_hom_snd, closedLevelMap_snd_assoc,
      closedLevelMap_snd]

end Langlands.Shimura.PEL.KottwitzPointCount
