import Langlands.Geometry.EtaleCoefficientDiagramPullback
import Langlands.Geometry.EtaleDerivedSheafCoherence

/-! # Cohomological pullback of geometric coefficient diagrams -/

noncomputable section

universe u v w wX₁ wX₂ wY₁ wY₂ wS wT wR

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.EtaleDerivedGlobalPullback

open EtaleInverseImage EtaleDerivedSections

variable {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (R : Type u) [CommRing R]
  [HasDerivedCategory.{wX₁} (ModuleSheaf X₁ R)] [HasDerivedCategory.{wX₂} (ModuleSheaf X₂ R)]
  [HasDerivedCategory.{wY₁} (ModuleSheaf Y₁ R)] [HasDerivedCategory.{wY₂} (ModuleSheaf Y₂ R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

omit [HasDerivedCategory.{wY₂} (ModuleSheaf Y₂ R)] in
@[reassoc]
private theorem cohomologyPullback_triangle (p : X₂ ⟶ X₁) (f : Y₁ ⟶ X₂) {g : Y₁ ⟶ X₁}
    (e : f ≫ p = g) (q : ℕ) (M : ModuleSheaf X₁ R) :
    (cohomologyPullback p R q).app M ≫
      (cohomologyPullback f R q).app ((inverseImage p R).obj M) ≫
      (cohomology Y₁ R q).map ((projectionInverseImageIso R p g f e).hom.app M) =
    (cohomologyPullback g R q).app M := by
  subst g
  simpa only [projectionInverseImageIso, inverseImageCongr_refl, Iso.trans_refl] using
    cohomologyPullback_comp R p f q M

/-- In a commuting square, cohomological pullback with coefficients commutes with the
vertical pullbacks when the upper coefficient map is the pullback of the lower one. -/
theorem cohomologyPullbackWithCoefficients_square
    (p₁ : Y₁ ⟶ X₁) (p₂ : Y₂ ⟶ X₂) (f : X₂ ⟶ X₁) (f' : Y₂ ⟶ Y₁)
    (s : p₂ ≫ f = f' ≫ p₁) (q : ℕ)
    {M : ModuleSheaf X₁ R} {N : ModuleSheaf X₂ R} (α : (inverseImage f R).obj M ⟶ N) :
    cohomologyPullbackWithCoefficients f R q α ≫ (cohomologyPullback p₂ R q).app N =
      (cohomologyPullback p₁ R q).app M ≫
        cohomologyPullbackWithCoefficients f' R q
          (squareInverseImageMap R p₁ p₂ f f' s M ≫ (inverseImage p₂ R).map α) := by
  have hn := (cohomologyPullback p₂ R q).naturality α
  dsimp only [Functor.comp_map] at hn
  simp only [cohomologyPullbackWithCoefficients, squareInverseImageMap, Functor.map_comp,
    Category.assoc]
  rw [hn, cohomologyPullback_triangle_assoc R p₁ f' rfl,
    ← cohomologyPullback_triangle_assoc R f p₂ s]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  rw [← Functor.map_comp]
  simp only [Functor.comp_obj, Category.id_comp]

end Langlands.Geometry.EtaleDerivedGlobalPullback

namespace Langlands.Geometry.EtaleGeometricDiagram.CoefficientDiagram

open EtaleDerivedSections EtaleDerivedGlobalPullback

variable {J : Type v} [Category.{w} J]
  {S T : J ⥤ Scheme.{u}ᵒᵖ} {R : Type u} [CommRing R]
  [∀ i : J, HasDerivedCategory.{wS} (ModuleSheaf (S.obj i).unop R)]
  [∀ i : J, HasDerivedCategory.{wT} (ModuleSheaf (T.obj i).unop R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- The cohomology of a coefficient diagram maps to the cohomology of its inverse image,
with vertex maps given by the actual scheme projections. -/
def cohomologyPullbackNatTrans (π : S ⟶ T) (D : CoefficientDiagram R S) (q : ℕ) :
    D.cohomology q ⟶ (pullback R π D).cohomology q where
  app i := (cohomologyPullback (diagramProjection π i) R q).app (D.obj i)
  naturality {i j} a := by
    rw [cohomology_map, cohomology_map, pullback_map]
    exact cohomologyPullbackWithCoefficients_square R (diagramProjection π i)
      (diagramProjection π j) (S.map a).unop (T.map a).unop (diagramProjection_square π a)
      q (D.map a)

end Langlands.Geometry.EtaleGeometricDiagram.CoefficientDiagram
