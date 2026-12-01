import Langlands.AlgebraicGeometry.AffineDeRhamProductFrontBack

/-! # The low-degree products on the affine product cover -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.Algebra Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

section Algebra

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

private lemma oneEquiv_mul_of_zero_one
    (z : ExteriorForms R A 1) (x : ExteriorForms R A 0) (y : ExteriorForms R A 1)
    (h : z.val = x.val * y.val) :
    exteriorPower.oneEquiv A Ω[A⁄R] z =
      exteriorPower.zeroEquiv A Ω[A⁄R] x • exteriorPower.oneEquiv A Ω[A⁄R] y := by
  apply (ExteriorAlgebra.ι_inj A _ _).mp
  rw [← coe_exteriorForms_one, h, coe_exteriorForms_zero, coe_exteriorForms_one,
    ← Algebra.smul_def, map_smul]

private lemma oneEquiv_mul_of_one_zero
    (z x : ExteriorForms R A 1) (y : ExteriorForms R A 0) (h : z.val = x.val * y.val) :
    exteriorPower.oneEquiv A Ω[A⁄R] z =
      exteriorPower.zeroEquiv A Ω[A⁄R] y • exteriorPower.oneEquiv A Ω[A⁄R] x := by
  apply oneEquiv_mul_of_zero_one z y x
  rw [h, coe_exteriorForms_zero, Algebra.commutes]

end Algebra

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  [IsSeparated πX] [IsSeparated πY]

local notation "W" => productAffineCover hP U V

/-- Pull back sections from a first front subtuple to the product tuple. -/
abbrev productFrontSectionMap (p q : ℕ) (σ : Fin (p + q + 1) → (W).I₀) :=
  sectionAlgHomOver p₁ hπ ((productCoverTuple_le_productFaces hP U V p q σ).trans inf_le_left)

/-- Pull back sections from a second back subtuple to the product tuple. -/
abbrev productBackSectionMap (p q : ℕ) (σ : Fin (p + q + 1) → (W).I₀) :=
  sectionAlgHomOver p₂ (hP.w.symm.trans hπ)
    ((productCoverTuple_le_productFaces hP U V p q σ).trans inf_le_right)

/-- In form degrees `(0, 0)` the front and back product is multiplication
of the pulled-back functions. -/
lemma affineProductExteriorCochain_zero_zero (p q : ℕ)
    (x : Cochains U (exteriorForms πX 0) p) (y : Cochains V (exteriorForms πY 0) q)
    (σ : Fin (p + q + 1) → (W).I₀) :
    cochainMap (W) (exteriorFormsZeroIso πP).hom (p + q)
        (affineProductExteriorCochain hπ hP U V p q 0 0 x y) σ =
      productFrontSectionMap hπ hP U V p q σ (cochainMap U (exteriorFormsZeroIso πX).hom p x (frontTuple U V (p := p) (q := q) σ)) *
        productBackSectionMap hπ hP U V p q σ (cochainMap V (exteriorFormsZeroIso πY).hom q y (backTuple U V (p := p) (q := q) σ)) := by
  let A := (sectionAlgebras πP).obj (op (Cech.inter (coverOpens (W)) σ))
  have h := coe_affineProductExteriorCochain hπ hP U V p q 0 0 x y σ
  simp only [coe_exteriorForms_zero, zeroEquiv_mapExterior, ← map_mul] at h
  exact (ExteriorAlgebra.algebraMap_leftInverse (R := A) Ω[A⁄R]).injective h

/-- In form degrees `(0, 1)` the front function multiplies the back one-form. -/
lemma affineProductExteriorCochain_zero_one (p q : ℕ)
    (x : Cochains U (exteriorForms πX 0) p) (y : Cochains V (exteriorForms πY 1) q)
    (σ : Fin (p + q + 1) → (W).I₀) :
    cochainMap (W) (exteriorFormsOneIso πP).hom (p + q)
        (affineProductExteriorCochain hπ hP U V p q 0 1 x y) σ =
      productFrontSectionMap hπ hP U V p q σ (cochainMap U (exteriorFormsZeroIso πX).hom p x (frontTuple U V (p := p) (q := q) σ)) •
        mapOne (productBackSectionMap hπ hP U V p q σ)
          (cochainMap V (exteriorFormsOneIso πY).hom q y (backTuple U V (p := p) (q := q) σ)) := by
  let A := (sectionAlgebras πP).obj (op (Cech.inter (coverOpens (W)) σ))
  have h := coe_affineProductExteriorCochain hπ hP U V p q 0 1 x y σ
  have e := oneEquiv_mul_of_zero_one (R := R) (A := A) _ _ _ h
  rw [zeroEquiv_mapExterior, oneEquiv_mapExterior] at e
  exact e

/-- In form degrees `(1, 0)` the back function multiplies the front one-form. -/
lemma affineProductExteriorCochain_one_zero (p q : ℕ)
    (x : Cochains U (exteriorForms πX 1) p) (y : Cochains V (exteriorForms πY 0) q)
    (σ : Fin (p + q + 1) → (W).I₀) :
    cochainMap (W) (exteriorFormsOneIso πP).hom (p + q)
        (affineProductExteriorCochain hπ hP U V p q 1 0 x y) σ =
      productBackSectionMap hπ hP U V p q σ (cochainMap V (exteriorFormsZeroIso πY).hom q y (backTuple U V (p := p) (q := q) σ)) •
        mapOne (productFrontSectionMap hπ hP U V p q σ)
          (cochainMap U (exteriorFormsOneIso πX).hom p x (frontTuple U V (p := p) (q := q) σ)) := by
  let A := (sectionAlgebras πP).obj (op (Cech.inter (coverOpens (W)) σ))
  have h := coe_affineProductExteriorCochain hπ hP U V p q 1 0 x y σ
  have e := oneEquiv_mul_of_one_zero (R := R) (A := A) _ _ _ h
  rw [zeroEquiv_mapExterior, oneEquiv_mapExterior] at e
  exact e

/-- In form degrees `(1, 1)` the product is the wedge of the front and back forms. -/
lemma affineProductExteriorCochain_one_one (p q : ℕ)
    (x : Cochains U (exteriorForms πX 1) p) (y : Cochains V (exteriorForms πY 1) q)
    (σ : Fin (p + q + 1) → (W).I₀) :
    cochainMap (W) (exteriorFormsTwoIso πP).hom (p + q)
        (affineProductExteriorCochain hπ hP U V p q 1 1 x y) σ =
      wedge (mapOne (productFrontSectionMap hπ hP U V p q σ)
          (cochainMap U (exteriorFormsOneIso πX).hom p x (frontTuple U V (p := p) (q := q) σ)))
        (mapOne (productBackSectionMap hπ hP U V p q σ)
          (cochainMap V (exteriorFormsOneIso πY).hom q y (backTuple U V (p := p) (q := q) σ))) := by
  apply Subtype.ext
  have h := coe_affineProductExteriorCochain hπ hP U V p q 1 1 x y σ
  simp only [coe_exteriorForms_one, oneEquiv_mapExterior, ← coe_wedge_one_one] at h
  exact h

end Langlands.AlgebraicGeometry.AffineCechDeRham
