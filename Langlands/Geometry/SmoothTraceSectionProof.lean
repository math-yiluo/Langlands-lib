import Langlands.Geometry.SmoothTraceSection
import WeilConjectures.TraceFormula.Dualizing
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ShriekCompositionPadicAlgCl

/-! # Splitting the smooth trace by adjunction -/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

/-- At an object in the essential image of `L`, the counit splits even after transporting
its source along an isomorphism `R.obj Y ≅ T`. -/
private theorem splitCounitOfIso {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {A T : C} {Y : D}
    (i : L.obj A ≅ Y) (e : R.obj Y ≅ T) :
    ∃ σ : Y ⟶ L.obj T, σ ≫ (L.map e.inv ≫ adj.counit.app Y) = 𝟙 Y := by
  refine ⟨i.inv ≫ L.map ((adj.homEquiv A Y) i.hom ≫ e.hom), ?_⟩
  rw [Category.assoc, ← Category.assoc (L.map _), ← L.map_comp, Category.assoc,
    e.hom_inv_id, Category.comp_id]
  exact (congrArg (i.inv ≫ ·) ((adj.homEquiv A Y).symm_apply_apply i.hom)).trans i.inv_hom_id

/-- A section of a smooth morphism gives a right inverse to its smooth trace. -/
theorem smoothTraceSection : SmoothTraceSectionStatement.{u} := by
  intro ℓ _ K _ _ _ X S _ _ _ _ _ _ p d _ s hs
  let i := (boundedConstructibleLowerShriekComp_padicAlgCl ℓ s p).symm ≪≫
    eqToIso (congrArg (fun f : S ⟶ S => boundedConstructibleLowerShriek ℓ f) hs) ≪≫
    boundedConstructibleLowerShriekId ℓ S
  exact splitCounitOfIso (boundedConstructibleUpperShriekAdjunction ℓ p)
    (i.app (𝟙_ _)) (boundedConstructibleSmoothPurityIso ℓ p d)

end Langlands.Geometry
