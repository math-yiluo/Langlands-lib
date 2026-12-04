import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Pullback on the relative Picard sheaf -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (i : Y ⟶ X)

/-- The pullback of a morphism of families along a test scheme. -/
abbrev familyMap (T : Over S) : pullback (i ≫ p) T.hom ⟶ pullback p T.hom :=
  pullback.lift (pullback.fst (i ≫ p) T.hom ≫ i) (pullback.snd (i ≫ p) T.hom)
    (by rw [Category.assoc, pullback.condition])

/-- Pulling back classes on the product families gives a natural map of Picard presheaves. -/
def picardPresheafPullback : picardPresheaf p ⟶ picardPresheaf (i ≫ p) where
  app T := ↾fun L => Scheme.Pic.map (familyMap p i T.unop) L
  naturality T T' g := by
    ext L
    change Scheme.Pic.map (familyMap p i T'.unop) (Scheme.Pic.map (baseChangeMap p g.unop) L) =
      Scheme.Pic.map (baseChangeMap (i ≫ p) g.unop) (Scheme.Pic.map (familyMap p i T.unop) L)
    rw [← Scheme.Pic.map_comp, ← Scheme.Pic.map_comp]
    congr 1
    apply pullback.hom_ext <;> simp [familyMap]

/-- Pullback of relative Picard classes along a morphism of families over the same base. -/
def relativePicardPullback : picardFunctor p ⟶ picardFunctor (i ≫ p) :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map
    (picardPresheafPullback p i)

@[simp]
theorem relativePicardPullback_toPicardFunctor (T : Over S) (L : (pullback p T.hom).Pic) :
    (relativePicardPullback p i).hom.app (op T) ((toPicardFunctor p).app (op T) L) =
      (toPicardFunctor (i ≫ p)).app (op T) (Scheme.Pic.map (familyMap p i T) L) :=
  (congrArg (fun η => η.app (op T) L)
    (toSheafify_naturality (Scheme.fppfTopology.over S) (picardPresheafPullback p i))).symm

end Langlands.AlgebraicGeometry.Picard
