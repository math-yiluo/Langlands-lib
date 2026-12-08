import Langlands.Shimura.PEL.HarrisKottwitzSpecialFrobenius

/-! # The residue automorphisms of a geometric special fibre -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisKottwitz

open NumberField IsDedekindDomain _root_.AlgebraicGeometry _root_.CategoryTheory
  _root_.CategoryTheory.Limits
open Langlands.GaloisRepresentation

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))

local notation "Xs" => placeGeometricSpecialFibre v f
local notation "pκ" => placeGeometricSpecialToResidueClosure v f
local notation "p₀" => placeGeometricSpecialToClosedFibre v f
local notation "κ" => LocalResidueClosure v

private abbrev residueSpectrumMap (g : LocalGroup v) : Spec (.of κ) ⟶ Spec (.of κ) :=
  Spec.map (CommRingCat.ofHom (localResidueAction v g).toRingHom)

private theorem residueSpectrumMap_mul (g h : LocalGroup v) :
    residueSpectrumMap v g ≫ residueSpectrumMap v h = residueSpectrumMap v (g * h) := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  change localResidueAction v g (localResidueAction v h x) = localResidueAction v (g * h) x
  rw [map_mul, AlgEquiv.mul_apply]

private theorem residueSpectrumMap_one : residueSpectrumMap v 1 = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (localResidueAction v 1).toRingHom) = _
  rw [map_one]
  exact Spec.map_id _

private theorem placeGeometricSpecialMap_toResidue (g : LocalGroup v) :
    placeGeometricSpecialMap v f g ≫ pκ = pκ ≫ residueSpectrumMap v g :=
  placeGeometricSpecialMap_residue v f g

private def pullbackGroupActionIso {S T U V : Scheme.{u}} {p : S ⟶ T}
    {q : S ⟶ U} {s : T ⟶ V} {t : U ⟶ V} (sq : IsPullback p q s t)
    {H : Type u} [Group H] (act : H → (S ⟶ S)) (baseAct : H → (U ⟶ U))
    (hp : ∀ g, act g ≫ p = p) (hq : ∀ g, act g ≫ q = q ≫ baseAct g)
    (hOne : baseAct 1 = 𝟙 _) (hMul : ∀ g h, baseAct g ≫ baseAct h = baseAct (g * h))
    (g : H) : S ≅ S where
  hom := act g
  inv := act g⁻¹
  hom_inv_id := by
    apply sq.hom_ext
    · rw [Category.assoc, hp, hp, Category.id_comp]
    · rw [Category.assoc, hq, ← Category.assoc, hq, Category.assoc, hMul, mul_inv_cancel,
        hOne, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply sq.hom_ext
    · rw [Category.assoc, hp, hp, Category.id_comp]
    · rw [Category.assoc, hq, ← Category.assoc, hq, Category.assoc, hMul, inv_mul_cancel,
        hOne, Category.comp_id, Category.id_comp]

/-- The geometric special-fibre endomorphism induced by a local Galois element
has inverse given by the inverse Galois element. -/
def placeGeometricSpecialMapIso (g : LocalGroup v) : Xs ≅ Xs :=
  pullbackGroupActionIso (placeGeometricSpecial_isPullback v f)
    (placeGeometricSpecialMap v f) (residueSpectrumMap v)
    (placeGeometricSpecialMap_closed v f) (placeGeometricSpecialMap_toResidue v f)
    (residueSpectrumMap_one v) (residueSpectrumMap_mul v) g

instance placeGeometricSpecialMap_isIso (g : LocalGroup v) : IsIso (placeGeometricSpecialMap v f g) :=
  inferInstanceAs (IsIso (placeGeometricSpecialMapIso v f g).hom)

end Langlands.Shimura.PEL.HarrisKottwitz
