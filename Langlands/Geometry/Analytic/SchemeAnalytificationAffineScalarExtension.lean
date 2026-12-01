import Langlands.Geometry.Analytic.AffineAnalytificationExtendedAtlasNaturality
import Langlands.Geometry.Analytic.SchemeAnalytificationAlgebraicBaseChange
import Langlands.Geometry.Analytic.SchemeAnalytificationAffineTests

/-! # Scalar extension for presented affine schemes in the localized analytic category -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analytic.SchemeAnalytification.Localized

open AffineAnalytification AffineSchemeAnalytification
open Langlands.AlgebraicGeometry.PointTopology (ringTestMap)
open AffinoidAtlasPresentation.GroundFieldExtension (localizedFunctor)

variable (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {X Y : (separatedLocallyFiniteTypeOver K).FullSubcategory}
  {A : Type} [CommRing A] [Algebra K A] {B : Type} [CommRing B] [Algebra K B]
  (P : Presentation X.obj.hom A) (Q : Presentation Y.obj.hom B)

private def presentedSchemeIso : X ≅ affineTestObject K P.polynomialPresentation :=
  ObjectProperty.isoMk (separatedLocallyFiniteTypeOver K) (Over.isoMk P.schemeIso P.over_base)

/-- A chosen affine scheme presentation gives the original polynomial-locus
 analytification as the localized analytification of the actual scheme. -/
def presentedAffineIso : localized K P.polynomialPresentation ≅ (localizedAnalytification K).obj X :=
  affineTestIso K P.polynomialPresentation ≪≫
    (localizedAnalytification K).mapIso (presentedSchemeIso K P).symm

/-- The affine comparison with the actual scheme retains the prescribed
 coordinate-algebra map. -/
theorem presentedAffineIso_naturality (a : Y ⟶ X) (φ : A →ₐ[K] B)
    (h : a.hom.left ≫ P.schemeIso.hom = Q.schemeIso.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    localizedHom K P.polynomialPresentation Q.polynomialPresentation φ ≫ (presentedAffineIso K P).hom =
      (presentedAffineIso K Q).hom ≫ (localizedAnalytification K).map a := by
  let F := localizedAnalytification K
  let S := presentedSchemeIso K P
  let T := presentedSchemeIso K Q
  let b : affineTestObject K Q.polynomialPresentation ⟶ affineTestObject K P.polynomialPresentation :=
    ObjectProperty.homMk (ringTestMap K φ)
  have eq : a ≫ S.hom = T.hom ≫ b := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact h
  have invEq : b ≫ S.inv = T.inv ≫ a := by
    apply (cancel_mono S.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eq, Iso.inv_hom_id_assoc]
  have m := congrArg F.map invEq
  simp only [Functor.map_comp] at m
  change localizedHom K P.polynomialPresentation Q.polynomialPresentation φ ≫
      ((affineTestIso K P.polynomialPresentation).hom ≫ F.map S.inv) =
    ((affineTestIso K Q.polynomialPresentation).hom ≫ F.map T.inv) ≫ F.map a
  rw [← Category.assoc, affineTestIso_naturality, Category.assoc, m, Category.assoc]

/-- Scalar extension of the actual analytification of a presented affine scheme
 is isomorphic to analytification of its actual algebraic pullback. -/
def presentedAffineScalarExtensionIso :
    ((localizedAnalytification K) ⋙ localizedFunctor K L).obj X ≅
      ((separatedOverBaseChange K L) ⋙ localizedAnalytification L).obj X :=
  (localizedFunctor K L).mapIso (presentedAffineIso K P).symm ≪≫
    localizedScalarExtensionBaseChangeIso K L P.polynomialPresentation ≪≫
    presentedAffineIso L (X := (separatedOverBaseChange K L).obj X) (P.baseChange L)

/-- The affine scalar-extension comparison is natural for a map of affine
 schemes with its induced algebra homomorphism in the chosen presentations. -/
theorem presentedAffineScalarExtensionIso_naturality (a : Y ⟶ X) (φ : A →ₐ[K] B)
    (h : a.hom.left ≫ P.schemeIso.hom = Q.schemeIso.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    ((localizedAnalytification K) ⋙ localizedFunctor K L).map a ≫
        (presentedAffineScalarExtensionIso K L (X := X) P).hom =
      (presentedAffineScalarExtensionIso K L (X := Y) Q).hom ≫
        ((separatedOverBaseChange K L) ⋙ localizedAnalytification L).map a := by
  let F := localizedAnalytification K
  let E := localizedFunctor K L
  let G := localizedAnalytification L
  let u := separatedOverBaseChange K L
  let S := presentedAffineIso K P
  let T := presentedAffineIso K Q
  let SL := presentedAffineIso L (X := u.obj X) (P.baseChange L)
  let TL := presentedAffineIso L (X := u.obj Y) (Q.baseChange L)
  let c := localizedScalarExtensionBaseChangeIso K L P.polynomialPresentation
  let d := localizedScalarExtensionBaseChangeIso K L Q.polynomialPresentation
  let m := localizedHom K P.polynomialPresentation Q.polynomialPresentation φ
  let φL := Algebra.TensorProduct.map (AlgHom.id L L) φ
  let mL := localizedHom L (P.baseChange L).polynomialPresentation
    (Q.baseChange L).polynomialPresentation φL
  have eq : m ≫ S.hom = T.hom ≫ F.map a := presentedAffineIso_naturality K P Q a φ h
  have invEq : F.map a ≫ S.inv = T.inv ≫ m := by
    apply (cancel_mono S.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eq, Iso.inv_hom_id_assoc]
  have h₁ := congrArg E.map invEq
  simp only [Functor.map_comp] at h₁
  have h₂ : E.map m ≫ c.hom = d.hom ≫ mL :=
    localizedScalarExtensionBaseChangeIso_naturality K L P.polynomialPresentation Q.polynomialPresentation φ
  have hb : (u.map a).hom.left ≫ (P.baseChange L).schemeIso.hom =
      (Q.baseChange L).schemeIso.hom ≫ Spec.map (CommRingCat.ofHom φL.toRingHom) :=
    P.baseChange_schemeIso_natural L Q a.hom.left (Over.w a.hom) φ h
  have h₃ : mL ≫ SL.hom = TL.hom ≫ G.map (u.map a) :=
    presentedAffineIso_naturality L (X := u.obj X) (Y := u.obj Y)
      (P.baseChange L) (Q.baseChange L) (u.map a) φL hb
  change E.map (F.map a) ≫ (E.map S.inv ≫ c.hom ≫ SL.hom) =
    (E.map T.inv ≫ d.hom ≫ TL.hom) ≫ G.map (u.map a)
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃]

end Langlands.Analytic.SchemeAnalytification.Localized
