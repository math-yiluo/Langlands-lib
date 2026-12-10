import Langlands.Global.AdelicGroupNormOneFunctorial
import Mathlib.Topology.LocalAtTarget

/-! # Restriction to one adelic character norm -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

variable (F : Type u) [Field F] [NumberField F]
  (G H : GroupScheme (Spec (CommRingCat.of F)))

/-- The kernel of the normalized adelic absolute value of a specified character. -/
abbrev characterNormOne (χ : AlgebraicCharacter F G) : Subgroup (AdelicGroupPoints F G) :=
  (characterNorm F G χ).toMonoidHom.ker

theorem isClosed_characterNormOne (χ : AlgebraicCharacter F G) :
    IsClosed (characterNormOne F G χ : Set (AdelicGroupPoints F G)) :=
  isClosed_eq (characterNorm F G χ).continuous continuous_const

/-- The diagonal map of rational points to the specified character norm kernel. -/
def rationalCharacterNormOne (χ : AlgebraicCharacter F G) :
    RationalGroupPoints F G →* characterNormOne F G χ :=
  (rational F G).codRestrict (characterNormOne F G χ) (characterNorm_rational F G χ)

/-- The actual rational subgroup in the specified character norm kernel. -/
abbrev rationalCharacterNormOneSubgroup (χ : AlgebraicCharacter F G) :
    Subgroup (characterNormOne F G χ) :=
  (rationalCharacterNormOne F G χ).range

variable (f : G ⟶ H) (χ : AlgebraicCharacter F H)

/-- The adelic map restricted to the norm kernels of a character and its pullback. -/
def mapCharacterNormOne : characterNormOne F G (f ≫ χ) →ₜ* characterNormOne F H χ where
  toMonoidHom := ((map F G H f).toMonoidHom.comp (characterNormOne F G (f ≫ χ)).subtype)
    |>.codRestrict _ (fun x => (characterNorm_comp F G H f χ x).symm.trans x.property)
  continuous_toFun := ((map F G H f).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem mapCharacterNormOne_val (x : characterNormOne F G (f ≫ χ)) :
    (mapCharacterNormOne F G H f χ x : AdelicGroupPoints F H) = map F G H f x := rfl

/-- Openness passes to the kernels because the source kernel is the full preimage. -/
theorem isOpenMap_mapCharacterNormOne (hopen : IsOpenMap (map F G H f)) :
    IsOpenMap (mapCharacterNormOne F G H f χ) := by
  let S : Set (AdelicGroupPoints F H) := characterNormOne F H χ
  have heq : (characterNormOne F G (f ≫ χ) : Set (AdelicGroupPoints F G)) =
      map F G H f ⁻¹' S := by
    ext x
    change characterNorm F G (f ≫ χ) x = 1 ↔ characterNorm F H χ (map F G H f x) = 1
    rw [characterNorm_comp]
  let e := Homeomorph.setCongr heq
  have h := (hopen.restrictPreimage S).comp e.isOpenMap
  exact h

/-- The restricted map commutes with the principal rational point maps. -/
theorem mapCharacterNormOne_rational (x : RationalGroupPoints F G) :
    mapCharacterNormOne F G H f χ (rationalCharacterNormOne F G (f ≫ χ) x) =
      rationalCharacterNormOne F H χ (G.affinePointsTarget f (CommAlgCat.of F F) x) := by
  apply Subtype.ext
  exact (DFunLike.congr_fun (rational_naturality F G f) x).symm

/-- Rational coset coverage of the full map passes to the restricted map. -/
theorem exists_mul_mapCharacterNormOne_inv_mem_rationalSubgroup
    (hcover : ∀ y : AdelicGroupPoints F H,
      ∃ b : AdelicGroupPoints F G, y * (map F G H f b)⁻¹ ∈ rationalSubgroup F H)
    (y : characterNormOne F H χ) :
    ∃ b : characterNormOne F G (f ≫ χ),
      y * (mapCharacterNormOne F G H f χ b)⁻¹ ∈ rationalCharacterNormOneSubgroup F H χ := by
  obtain ⟨b, d, hd⟩ := hcover y
  have hd' : rational F H d = (y : AdelicGroupPoints F H) * (map F G H f b)⁻¹ := hd
  have hm := congrArg (characterNorm F H χ) hd'
  rw [characterNorm_rational, map_mul, map_inv, show characterNorm F H χ y = 1 from y.property,
    one_mul, ← characterNorm_comp] at hm
  have hb : b ∈ characterNormOne F G (f ≫ χ) := inv_eq_one.mp hm.symm
  exact ⟨⟨b, hb⟩, d, Subtype.ext hd'⟩

end Langlands.Global.AdelicGroupPoints
