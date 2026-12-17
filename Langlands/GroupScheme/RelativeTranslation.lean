import Langlands.GroupScheme.SchemeAction

/-! # Translation on the pullback of a scheme action -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SchemeAction

universe u

variable {S T : Scheme.{u}} {G : GroupScheme S} {X : Over S}
  (a : SchemeAction G X) (f : T ⟶ S)

/-- The parameter of a test over `T`, viewed over `S`. -/
def parameter (Y : Over T) : (Over.map f).obj Y ⟶ Over.mk f :=
  Over.homMk Y.hom rfl

/-- Translation of the pullback `X ×_S T` by a `T`-valued point of the group. -/
def relativeTranslation (p : Over.mk f ⟶ G.X) :
    (Over.pullback f).obj X ⟶ (Over.pullback f).obj X :=
  let adj := Over.mapPullbackAdj f
  adj.homEquiv _ X (a.act (parameter f _ ≫ p) ((adj.homEquiv _ X).symm (𝟙 _)))

/-- Translation on a test over `T` acts by the restriction of the given point. -/
theorem relativeTranslation_apply (p : Over.mk f ⟶ G.X) {Y : Over T}
    (y : Y ⟶ (Over.pullback f).obj X) :
    ((Over.mapPullbackAdj f).homEquiv Y X).symm (y ≫ a.relativeTranslation f p) =
      a.act (parameter f Y ≫ p) (((Over.mapPullbackAdj f).homEquiv Y X).symm y) := by
  have h : (Over.map f).map y ≫ parameter f _ = parameter f Y := by
    exact Over.OverMorphism.ext (Over.w y)
  rw [Adjunction.homEquiv_naturality_left_symm, relativeTranslation]
  rw [Equiv.symm_apply_apply, a.naturality, ← Category.assoc, h,
    ← Adjunction.homEquiv_naturality_left_symm, Category.comp_id]

theorem relativeTranslation_comp (p q : Over.mk f ⟶ G.X) :
    a.relativeTranslation f p ≫ a.relativeTranslation f q = a.relativeTranslation f (q * p) := by
  apply ((Over.mapPullbackAdj f).homEquiv _ X).symm.injective
  rw [relativeTranslation_apply, relativeTranslation, relativeTranslation]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← a.act_mul, MonObj.comp_mul]

theorem relativeTranslation_one : a.relativeTranslation f 1 = 𝟙 _ := by
  rw [relativeTranslation]
  rw [MonObj.comp_one, a.act_one, Equiv.apply_symm_apply]

instance (p : Over.mk f ⟶ G.X) : IsIso (a.relativeTranslation f p) :=
  ⟨⟨a.relativeTranslation f p⁻¹, by rw [relativeTranslation_comp, inv_mul_cancel, relativeTranslation_one],
    by rw [relativeTranslation_comp, mul_inv_cancel, relativeTranslation_one]⟩⟩

instance (p : Over.mk f ⟶ G.X) : IsIso (a.relativeTranslation f p).left :=
  inferInstanceAs (IsIso ((Over.forget T).map (a.relativeTranslation f p)))

end Langlands.GroupScheme.SchemeAction
