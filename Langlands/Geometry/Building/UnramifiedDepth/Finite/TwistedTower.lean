import Langlands.Geometry.Building.UnramifiedDepth.Finite.UpperLie
import Langlands.Geometry.Building.UnramifiedDepth.Finite.TowerTriangle
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Cancellation of the apartment translation in the coefficient towers -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

section InnerMap

variable {k K R A : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing R] [CommRing A] [Algebra R k] [Algebra A K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  (f : baseChanged k K G ⟶ H)

/-- Extending an inner automorphism on Lie points conjugates by the extended
rational point in the target group. -/
theorem map_baseChangeMap_innerIso (q : rationalPoints G) (X : GenericLie R G) :
    GenericLie.map A f (GenericLie.baseChangeMap R A K G (GenericLie.map R (G.innerIso q).hom X)) =
      GenericLie.map A (H.innerIso (rationalPoints.map f (rationalExtend k K G q))).hom
        (GenericLie.map A f (GenericLie.baseChangeMap R A K G X)) := by
  rw [GenericLie.baseChangeMap_target, baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint,
    ← GenericLie.map_comp, GroupScheme.innerIso_hom_comp, GenericLie.map_comp]
  rfl

end InnerMap

section Upper

variable (l L K : Type u) [Field l] [Field L] [Field K]
  [Algebra l L] [Algebra L K] [Algebra l K] [IsScalarTower l L K]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  (f : baseChanged l K G ⟶ H)
  (S A : Type u) [CommRing A] [Algebra A K]

/-- Scalar extension on upper Lie points, followed by conjugation by the
image of a rational point over the finite field. -/
def translatedUpperLieMap (q : rationalPoints G) :
    GenericLie S (baseChanged l L G) →+ GenericLie A H :=
  let p := rationalPoints.map f (rationalExtend l K G q)
  upperLieMap l L K (f ≫ (H.innerIso p).hom) S A

variable [CommRing S] [Algebra S L] (R : Type u) [CommRing R] [Algebra R l]

/-- In the upper Lie tower, a conjugation over the finite field cancels
conjugation by the inverse image point in the target. -/
theorem upperLieMap_twisted_baseChangeMap (q : rationalPoints G) (X : GenericLie R G) :
    translatedUpperLieMap l L K f S A q
      (GenericLie.baseChangeMap R S L G (GenericLie.map R (G.innerIso q⁻¹).hom X)) =
      GenericLie.map A f (GenericLie.baseChangeMap R A K G X) := by
  let p := rationalPoints.map f (rationalExtend l K G q)
  change upperLieMap l L K (f ≫ (H.innerIso p).hom) S A
    (GenericLie.baseChangeMap R S L G (GenericLie.map R (G.innerIso q⁻¹).hom X)) = _
  rw [upperLieMap_baseChangeMap, GenericLie.map_comp, map_baseChangeMap_innerIso f]
  have hp : rationalPoints.map f (rationalExtend l K G q⁻¹) = p⁻¹ := by
    rw [map_inv, map_inv]
  rw [hp, ← GenericLie.map_comp, H.innerIso_inv_hom,
    (H.innerIso p).inv_hom_id, GenericLie.map_id]

end Upper

section FiniteTower

variable (k l L K : Type u) [Field k] [Field l] [Field L] [Field K]
  [Algebra k l] [Algebra l L] [Algebra l K] [Algebra k K] [IsScalarTower k l K]
  [Algebra L K] [IsScalarTower l L K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

local notation "Gₗ" => baseChanged k l G
local notation "G_L" => baseChanged l L (baseChanged k l G)
local notation "G_K" => baseChanged k K G

/-- The upper group identification for a point in a rationally translated
finite-field apartment. -/
def twistedUpperGroupIso (q : rationalPoints Gₗ) : baseChanged L K G_L ≅ G_K :=
  upperGroupIso k l L K G ≪≫
    (G_K).innerIso (upperGroupPointMap k l L K G (rationalExtend l L Gₗ q))

omit [IsAffineHom G.X.hom] in
/-- The point map between the upper groups in the translated coordinates. -/
def translatedUpperPointMap (q : rationalPoints Gₗ) : rationalPoints G_L →* rationalPoints G_K :=
  let θ := upperGroupPointMap k l L K G
  (MulAut.conj (θ (rationalExtend l L Gₗ q))).toMonoidHom.comp θ

private theorem cancel_translated_extension {J J' : Type u} [Group J] [Group J']
    (f : J →* J') (p z : J) :
    (MulAut.conj (f p)) (f ((MulAut.conj p⁻¹) z)) = f z := by
  simp [mul_assoc]

omit [IsAffineHom G.X.hom] in
/-- The two point extensions and the inner automorphism can be applied in
succession for the translated upper map. -/
theorem twistedUpperPointMap_extend (q : rationalPoints Gₗ) :
    MoyPrasadHom.TowerTriangle (rationalExtend k l G) (MulAut.conj q⁻¹)
      (rationalExtend l L Gₗ) (translatedUpperPointMap k l L K G q) (rationalExtend k K G) := by
  intro x
  simp only [translatedUpperPointMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [upperGroupPointMap_extend, upperGroupPointMap_extend, cancel_translated_extension,
    relativeRationalExtend_extend]

omit [IsAffineHom G.X.hom] in
/-- The translated upper isomorphism factors through the two tower maps. -/
theorem twistedUpperGroupIso_hom_eq (q : rationalPoints Gₗ) :
    (twistedUpperGroupIso k l L K G q).hom =
      (towerBaseChangeIso l L K Gₗ).hom ≫ (towerBaseChangeIso k l K G).hom ≫
        ((G_K).innerIso (rationalPoints.map (towerBaseChangeIso k l K G).hom
          (rationalExtend l K Gₗ q))).hom := by
  have hp := (upperGroupPointMap_extend k l L K G q).trans
    (towerBaseChangeIso_map_extend k l K G q).symm
  unfold twistedUpperGroupIso
  rw [hp, Iso.trans_hom, upperGroupIso, Iso.trans_hom, Category.assoc]

variable (R₀ R S A : Type u) [CommRing R₀] [CommRing R] [CommRing S] [CommRing A]
  [Algebra R₀ k] [Algebra R l] [Algebra S L] [Algebra A K]

/-- The same cancellation holds for the differential, with the direct
tower comparison on the original Lie vector. -/
theorem twistedUpperLieMap_extend (q : rationalPoints Gₗ) :
    MoyPrasadHom.TowerTriangle (GenericLie.baseChangeMap R₀ R l G)
      (GenericLie.map R ((Gₗ).innerIso q⁻¹).hom) (GenericLie.baseChangeMap R S L Gₗ)
      (translatedUpperLieMap l L K (towerBaseChangeIso k l K G).hom S A q)
      (GenericLie.baseChangeMap R₀ A K G) := by
  intro X
  exact (upperLieMap_twisted_baseChangeMap l L K (towerBaseChangeIso k l K G).hom
    S A R q (GenericLie.baseChangeMap R₀ R l G X)).trans
      (GenericLie.baseChangeMap_tower G R₀ R A X)

end FiniteTower

end Langlands.Geometry.Building
