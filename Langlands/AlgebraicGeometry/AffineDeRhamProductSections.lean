import Langlands.AlgebraicGeometry.AffineDeRhamProductNaturality
import Langlands.AlgebraicGeometry.AffineCechDeRhamCoverPullback
import Langlands.AlgebraicGeometry.Picard.FieldTwoAxisH1Injectivity.ProductCover

/-! # Exterior forms on products of actual affine opens -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped DirectSum TensorProduct

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.Algebra RelativeForms
open Langlands.LinearAlgebra.ExteriorPower (Bidegree)
open Langlands.AlgebraicGeometry.Picard.FieldTwoAxisH1Injectivity
  (prodOpen secHom_comp_fst secHom_comp_snd isPushout_appLE)
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (secHom)

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)

/-- The homogeneous exterior forms on an open, with the section algebra
induced by the structure map of the scheme. -/
abbrev AffineExteriorSections {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of R))
    (W : Z.Opens) (n : ℕ) : Type u :=
  ExteriorForms R ((sectionAlgebras f).obj (op W) : Type u) n

private abbrev Sec {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of R)) (W : Z.Opens) :=
  (sectionAlgebras f).obj (op W)

private abbrev leftProjectionSections (U : X.Opens) (V : Y.Opens) :=
  p₁.appLE U (prodOpen p₁ p₂ U V) inf_le_left

private abbrev rightProjectionSections (U : X.Opens) (V : Y.Opens) :=
  p₂.appLE V (prodOpen p₁ p₂ U V) inf_le_right

variable (U : X.Opens) (V : Y.Opens)

@[instance_reducible]
private def leftProductAlgebra :
    Algebra (Sec πX U) (Sec πP (prodOpen p₁ p₂ U V)) :=
  (leftProjectionSections (p₁ := p₁) (p₂ := p₂) U V).hom.toAlgebra

@[instance_reducible]
private def rightProductAlgebra :
    Algebra (Sec πY V) (Sec πP (prodOpen p₁ p₂ U V)) :=
  (rightProjectionSections (p₁ := p₁) (p₂ := p₂) U V).hom.toAlgebra

include hπ in
private lemma leftProductTower :
    letI := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
    IsScalarTower R (Sec πX U) (Sec πP (prodOpen p₁ p₂ U V)) := by
  let := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change (secHom πP (prodOpen p₁ p₂ U V)).hom r =
    (secHom πX U ≫ p₁.appLE U (prodOpen p₁ p₂ U V) inf_le_left).hom r
  rw [secHom_comp_fst, hπ]

include hπ hP in
private lemma rightProductTower :
    letI := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
    IsScalarTower R (Sec πY V) (Sec πP (prodOpen p₁ p₂ U V)) := by
  let := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change (secHom πP (prodOpen p₁ p₂ U V)).hom r =
    (secHom πY V ≫ p₂.appLE V (prodOpen p₁ p₂ U V) inf_le_right).hom r
  rw [secHom_comp_snd, ← hP.w, hπ]

private lemma productSectionPushout (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    letI := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
    letI := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
    letI := leftProductTower (p₂ := p₂) hπ U V
    letI := rightProductTower hπ hP U V
    Algebra.IsPushout R (Sec πX U) (Sec πY V) (Sec πP (prodOpen p₁ p₂ U V)) := by
  let := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := leftProductTower (p₂ := p₂) hπ U V
  let := rightProductTower hπ hP U V
  exact CommRingCat.isPushout_iff_isPushout.mp (isPushout_appLE hP hU hV)

include hπ hP in
/-- The degreewise exterior product equivalence on the section rings of
two affine opens and their actual product open. -/
def exteriorFormsProductSections (hU : IsAffineOpen U) (hV : IsAffineOpen V) (n : ℕ) :
    ExteriorFormProductPieces R (Sec πX U) (Sec πY V) n ≃ₗ[R]
      AffineExteriorSections πP (prodOpen p₁ p₂ U V) n := by
  let := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := leftProductTower (p₂ := p₂) hπ U V
  let := rightProductTower hπ hP U V
  let := productSectionPushout hπ hP U V hU hV
  exact kaehlerExteriorProductEquiv R (Sec πX U) (Sec πY V) (Sec πP (prodOpen p₁ p₂ U V)) n

/-- The exterior product on these opens in a fixed bidegree. -/
def exteriorSectionProduct (hU : IsAffineOpen U) (hV : IsAffineOpen V) (p q : ℕ) :
    AffineExteriorSections πX U p ⊗[R] AffineExteriorSections πY V q →ₗ[R]
      AffineExteriorSections πP (prodOpen p₁ p₂ U V) (p + q) :=
  (exteriorFormsProductSections hπ hP U V hU hV (p + q)).toLinearMap.comp
    (DirectSum.lof R (Bidegree (p + q))
      (fun b => AffineExteriorSections πX U b.1.1 ⊗[R] AffineExteriorSections πY V b.1.2)
      ⟨(p, q), rfl⟩)

/-- Ring restriction along an inclusion of opens in the same scheme. -/
abbrev restrictSectionAlgebra {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of R))
    {W W' : Z.Opens} (h : W' ≤ W) : Sec f W →ₐ[R] Sec f W' :=
  ((sectionAlgebras f).map (homOfLE h).op).hom

set_option maxRecDepth 1024 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricted to an open of the product, the exterior product is the
ordered product of the two projection pullbacks. -/
lemma coe_restrict_exteriorSectionProduct (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {W : P.Opens} (leW : W ≤ prodOpen p₁ p₂ U V) (p q : ℕ)
    (x : AffineExteriorSections πX U p) (y : AffineExteriorSections πY V q) :
    (mapExterior (restrictSectionAlgebra πP leW) (p + q)
        (exteriorSectionProduct hπ hP U V hU hV p q (x ⊗ₜ[R] y)) :
          ExteriorAlgebra (Sec πP W) Ω[Sec πP W⁄R]) =
      (mapExterior (sectionAlgHomOver p₁ hπ (leW.trans inf_le_left)) p x :
        ExteriorAlgebra (Sec πP W) Ω[Sec πP W⁄R]) *
      (mapExterior (sectionAlgHomOver p₂ (hP.w.symm.trans hπ) (leW.trans inf_le_right)) q y :
        ExteriorAlgebra (Sec πP W) Ω[Sec πP W⁄R]) := by
  let := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := leftProductTower (p₂ := p₂) hπ U V
  let := rightProductTower hπ hP U V
  let := productSectionPushout hπ hP U V hU hV
  let r := restrictSectionAlgebra πP leW
  have h₁ : r.comp (IsScalarTower.toAlgHom R (Sec πX U) (Sec πP (prodOpen p₁ p₂ U V))) =
      sectionAlgHomOver p₁ hπ (leW.trans inf_le_left) := by
    ext z
    change (p₁.appLE U (prodOpen p₁ p₂ U V) inf_le_left ≫ P.presheaf.map (homOfLE leW).op).hom z =
      (p₁.appLE U W (leW.trans inf_le_left)).hom z
    rw [Scheme.Hom.appLE_map]
  have h₂ : r.comp (IsScalarTower.toAlgHom R (Sec πY V) (Sec πP (prodOpen p₁ p₂ U V))) =
      sectionAlgHomOver p₂ (hP.w.symm.trans hπ) (leW.trans inf_le_right) := by
    ext z
    change (p₂.appLE V (prodOpen p₁ p₂ U V) inf_le_right ≫ P.presheaf.map (homOfLE leW).op).hom z =
      (p₂.appLE V W (leW.trans inf_le_right)).hom z
    rw [Scheme.Hom.appLE_map]
  have h := coe_mapExterior_exteriorFormProduct r p q x y
  rw [h₁, h₂] at h
  change (mapExterior r (p + q)
    (exteriorFormProduct R (Sec πX U) (Sec πY V) (Sec πP (prodOpen p₁ p₂ U V))
      p q (x ⊗ₜ[R] y)) : ExteriorAlgebra (Sec πP W) Ω[Sec πP W⁄R]) = _
  exact h

private lemma leftProjectionSections_restrict {U' : X.Opens} {V' : Y.Opens}
    (hU' : U' ≤ U) (hV' : V' ≤ V) (a : Sec πX U) :
    restrictSectionAlgebra πP
      (inf_le_inf (p₁.preimage_mono hU') (p₂.preimage_mono hV'))
      ((leftProjectionSections (p₁ := p₁) (p₂ := p₂) U V).hom a) =
    (leftProjectionSections (p₁ := p₁) (p₂ := p₂) U' V').hom (restrictSectionAlgebra πX hU' a) := by
  let h := inf_le_inf (p₁.preimage_mono hU') (p₂.preimage_mono hV')
  change ((p₁.appLE U (prodOpen p₁ p₂ U V) inf_le_left ≫ P.presheaf.map (homOfLE h).op).hom a) =
    ((X.presheaf.map (homOfLE hU').op ≫ p₁.appLE U' (prodOpen p₁ p₂ U' V') inf_le_left).hom a)
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

private lemma rightProjectionSections_restrict {U' : X.Opens} {V' : Y.Opens}
    (hU' : U' ≤ U) (hV' : V' ≤ V) (b : Sec πY V) :
    restrictSectionAlgebra πP
      (inf_le_inf (p₁.preimage_mono hU') (p₂.preimage_mono hV'))
      ((rightProjectionSections (p₁ := p₁) (p₂ := p₂) U V).hom b) =
    (rightProjectionSections (p₁ := p₁) (p₂ := p₂) U' V').hom (restrictSectionAlgebra πY hV' b) := by
  let h := inf_le_inf (p₁.preimage_mono hU') (p₂.preimage_mono hV')
  change ((p₂.appLE V (prodOpen p₁ p₂ U V) inf_le_right ≫ P.presheaf.map (homOfLE h).op).hom b) =
    ((Y.presheaf.map (homOfLE hV').op ≫ p₂.appLE V' (prodOpen p₁ p₂ U' V') inf_le_right).hom b)
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Restriction to smaller affine opens in the two factors commutes with
the exterior product in every bidegree. -/
theorem exteriorSectionProduct_restrict {U' : X.Opens} {V' : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hU' : IsAffineOpen U') (hV' : IsAffineOpen V')
    (leU : U' ≤ U) (leV : V' ≤ V) (p q : ℕ) :
    (mapExteriorLinear (restrictSectionAlgebra πP
        (inf_le_inf (p₁.preimage_mono leU) (p₂.preimage_mono leV))) (p + q)).comp
      (exteriorSectionProduct hπ hP U V hU hV p q) =
    (exteriorSectionProduct hπ hP U' V' hU' hV' p q).comp
      (TensorProduct.map (mapExteriorLinear (restrictSectionAlgebra πX leU) p)
        (mapExteriorLinear (restrictSectionAlgebra πY leV) q)) := by
  let := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := leftProductTower (p₂ := p₂) hπ U V
  let := rightProductTower hπ hP U V
  let := productSectionPushout hπ hP U V hU hV
  let := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U' V'
  let := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U' V'
  let := leftProductTower (p₂ := p₂) hπ U' V'
  let := rightProductTower hπ hP U' V'
  let := productSectionPushout hπ hP U' V' hU' hV'
  exact exteriorFormProduct_natural p q (restrictSectionAlgebra πX leU)
    (restrictSectionAlgebra πY leV)
    (restrictSectionAlgebra πP (inf_le_inf (p₁.preimage_mono leU) (p₂.preimage_mono leV)))
    (leftProjectionSections_restrict U V leU leV) (rightProjectionSections_restrict U V leU leV)

set_option maxRecDepth 1024 in
set_option backward.isDefEq.respectTransparency false in
/-- On product sections, the exterior differential follows the signed
Leibniz formula in the two form degrees. -/
theorem dExterior_exteriorSectionProduct (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (a b : ℕ) (hab : a + b ≤ 2)
    (x : AffineExteriorSections πX U a) (y : AffineExteriorSections πY V b) :
    dExterior R (Sec πP (prodOpen p₁ p₂ U V)) (a + b) hab
        (exteriorSectionProduct hπ hP U V hU hV a b (x ⊗ₜ[R] y)) =
      exteriorDegreeEquiv R (Sec πP (prodOpen p₁ p₂ U V)) (Nat.succ_add a b)
        (exteriorSectionProduct hπ hP U V hU hV (a + 1) b
          (dExterior R (Sec πX U) a (by omega) x ⊗ₜ[R] y)) +
      (-1 : R) ^ a • exteriorSectionProduct hπ hP U V hU hV a (b + 1)
        (x ⊗ₜ[R] dExterior R (Sec πY V) b (by omega) y) := by
  let := leftProductAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := rightProductAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := leftProductTower (p₂ := p₂) hπ U V
  let := rightProductTower hπ hP U V
  let := productSectionPushout hπ hP U V hU hV
  exact dExterior_exteriorFormProduct_tmul R (Sec πX U) (Sec πY V) (Sec πP (prodOpen p₁ p₂ U V))
    a b hab x y

end Langlands.AlgebraicGeometry.AffineCechDeRham
