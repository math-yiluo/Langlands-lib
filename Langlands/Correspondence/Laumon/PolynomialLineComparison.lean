import Langlands.Correspondence.Laumon.RelativeAffineLine
import Langlands.Correspondence.Laumon.PolynomialZeroFamilyOver
import WeilConjectures.AlgebraicGeometry.DeformationSpace

/-!
# Comparing the two affine-line models

The spectrum of `k[T]` maps isomorphically to the affine-space line by the
coordinate `T`. Under this comparison polynomial evaluation at zero gives
the zero section and substitution of `T^m` gives the power of the coordinate.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

open Scheme

variable {k : Type u} [Field k]

local notation "A" => relativeAffineLine (point k)
local notation "P" => affineSchemeOver k (Polynomial k)
local notation "Z" m => affineSchemeOver k (AdjoinRoot ((X : k[X]) ^ m))
local notation "o" => relativeLineZero (point k)
local notation "oP" => polynomialPoint (0 : k)
local notation "coord" => AffineSpace.lineCoord (Spec (CommRingCat.of k))

local notation "lineIso" => polynomialLineOverIso k

@[reassoc (attr := simp)]
lemma polynomialPoint_zero_comp_lineComparison : oP ≫ (lineIso).hom = o := by
  ext1
  exact polynomialLineOverIso_origin k

lemma polynomialLineComparison_appTop_coord :
    (lineIso).hom.left.appTop coord = (ΓSpecIso (.of k[X])).inv Polynomial.X :=
  polynomialSpecIsoAffineLine_appTop_coord k _

/-- The comparison induces the identity on the zero fibre. -/
lemma isPullback_polynomialLineComparison :
    IsPullback (𝟙 (point k)) oP o (lineIso).hom :=
  IsPullback.of_horiz_isIso ⟨by simpa only [Category.id_comp] using
    (polynomialPoint_zero_comp_lineComparison (k := k)).symm⟩

private lemma polynomialPower_coord (m : ℕ) :
    (polynomialMapOver ((X : k[X]) ^ m) ≫ (lineIso).hom).left.appTop coord =
      ((lineIso).hom.left.appTop coord) ^ m := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    polynomialLineComparison_appTop_coord]
  change (Spec.map (CommRingCat.ofHom (Polynomial.aeval (X ^ m : k[X])).toRingHom)).appTop
    ((ΓSpecIso (.of k[X])).inv Polynomial.X) = _
  rw [← CommRingCat.comp_apply, ← ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

variable {U B : Over (Spec (.of k))}

/-- An affine-line coordinate expressed in the polynomial model. -/
def coordinateToPolynomialLine (t : U ⟶ A) : U ⟶ P :=
  t ≫ inv (lineIso).hom

@[reassoc (attr := simp)]
lemma coordinateToPolynomialLine_comp (t : U ⟶ A) :
    coordinateToPolynomialLine t ≫ (lineIso).hom = t := by
  simp [coordinateToPolynomialLine]

lemma coordinateToPolynomialLine_power (t : U ⟶ A) (m : ℕ) :
    coordinateToPolynomialLine t ≫ (polynomialMapOver ((X : k[X]) ^ m) ≫
        (lineIso).hom) =
      affineLineFunction U ((t.left.appTop coord) ^ m) := by
  apply affineLine_hom_ext
  rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    polynomialPower_coord, map_pow, affineLineFunction_coord]
  congr 1
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left,
    coordinateToPolynomialLine_comp]

/-- The zero scheme of a power is the inverse image of the thick origin under the
unpowered coordinate. -/
theorem exists_isPullback_polynomialPower (t : U ⟶ A) (m : ℕ) {i : B ⟶ U}
    (sq : IsPullback (toPoint B) i o (affineLineFunction U ((t.left.appTop coord) ^ m))) :
    ∃ r : B ⟶ Z m, IsPullback r i (polynomialZeroInclusionOver ((X : k[X]) ^ m))
      (coordinateToPolynomialLine t) := by
  have sm := (isPullback_polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)).flip
  have s := sm.paste_horiz (isPullback_polynomialLineComparison (k := k))
  rw [Category.comp_id] at s
  rw [← coordinateToPolynomialLine_power t m] at sq
  exact ⟨_, sq.of_right' s⟩

/-- In the polynomial model the reduced point is the inverse image of the reduced origin
under a coordinate that cuts out that point. -/
theorem isPullback_coordinateToPolynomialLine (t : U ⟶ A) (x : RationalPoint U)
    (sq : IsPullback (𝟙 (point k)) x o t) :
    IsPullback (𝟙 (point k)) x oP (coordinateToPolynomialLine t) := by
  have h : IsPullback (𝟙 (point k) ≫ 𝟙 (point k)) x o
      (coordinateToPolynomialLine t ≫ (lineIso).hom) := by
    simpa only [Category.id_comp, coordinateToPolynomialLine_comp] using sq
  refine h.of_right ?_ isPullback_polynomialLineComparison
  apply (cancel_mono (lineIso).hom).mp
  rw [Category.id_comp, polynomialPoint_zero_comp_lineComparison, Category.assoc,
    coordinateToPolynomialLine_comp]
  simpa only [Category.id_comp] using sq.w

/-- The reduction square on a power fibre is cartesian when the coordinate cuts out
the given reduced point. -/
theorem isPullback_polynomialOriginReduction {m : ℕ} (hm : 0 < m)
    {i : B ⟶ U} {r : B ⟶ Z m} {t : U ⟶ A} (b : RationalPoint B)
    (sq : IsPullback r i (polynomialZeroInclusionOver ((X : k[X]) ^ m))
      (coordinateToPolynomialLine t))
    (sx : IsPullback (𝟙 (point k)) (b ≫ i) o t) :
    IsPullback (𝟙 (point k)) b (polynomialOriginReduction hm) r := by
  let j := polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)
  have hs : IsPullback (𝟙 (point k)) (b ≫ i) (polynomialOriginReduction hm ≫ j)
      (coordinateToPolynomialLine t) := by
    rw [polynomialOriginReduction_comp_inclusion]
    exact isPullback_coordinateToPolynomialLine t (b ≫ i) sx
  have : Mono j := by
    change Mono (polynomialZeroInclusionOver ((X : k[X]) ^ m))
    have : Mono (polynomialPoint (0 : k)) := ⟨fun _ _ _ ↦ toPoint_ext _ _⟩
    exact (isPullback_polynomialZeroInclusionOver (k := k) ((X : k[X]) ^ m)).flip.mono_snd_of_mono
  refine hs.of_bot ?_ sq
  apply (cancel_mono j).mp
  rw [Category.id_comp, Category.assoc, sq.w, ← Category.assoc]
  simpa only [Category.id_comp] using hs.w

end Langlands.Henniart.Laumon
