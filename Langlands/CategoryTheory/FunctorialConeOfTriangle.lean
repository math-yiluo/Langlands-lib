import Langlands.CategoryTheory.FunctorialCone

/-!
# Functorial cones from functors to distinguished triangles

A functor `T : C ⥤ Triangle D` with distinguished values, whose first two vertices are identified
with functors `F` and `G` compatibly with a natural transformation `α : F ⟶ G`, gives a functorial
cone of `α` (`FunctorialCone.ofTriangleFunctor`): its third vertices. The triangles of this
functorial cone are isomorphic to the triangles `T X` (`FunctorialCone.ofTriangleFunctorTriangleIso`).
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D} {α : F ⟶ G}

namespace FunctorialCone

private lemma comm_aux₁ {𝒞 : Type*} [Category* 𝒞] {A A' B B' : 𝒞} {m : A ⟶ B} {r : A' ⟶ B'}
    (e₁ : A ≅ A') (e₂ : B ≅ B') (h : m ≫ e₂.hom = e₁.hom ≫ r) : r ≫ e₂.inv = e₁.inv ≫ m := by
  rw [← cancel_epi e₁.hom, ← Category.assoc, ← h]
  simp

private lemma comm_aux₃ {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (S : 𝒞 ⥤ 𝒟) {A A' : 𝒞}
    {Z : 𝒟} (w : Z ⟶ S.obj A) (e : A ≅ A') : (w ≫ S.map e.hom) ≫ S.map e.inv = 𝟙 Z ≫ w := by
  rw [Category.assoc, ← S.map_comp, e.hom_inv_id, S.map_id, Category.comp_id, Category.id_comp]

variable (T : C ⥤ Triangle D) (e₁ : T ⋙ Triangle.π₁ ≅ F) (e₂ : T ⋙ Triangle.π₂ ≅ G)
  (h : Functor.whiskerLeft T Triangle.π₁Toπ₂ ≫ e₂.hom = e₁.hom ≫ α)

/-- For a functor `T` to triangles whose first two vertices are identified with `F` and `G`
compatibly with `α`, the triangle on `α.app X` with third vertex that of `T.obj X` is isomorphic
to `T.obj X`. -/
noncomputable def ofTriangleFunctorIso (X : C) :
    Triangle.mk (α.app X) ((e₂.inv ≫ Functor.whiskerLeft T Triangle.π₂Toπ₃).app X)
        ((Functor.whiskerLeft T Triangle.π₃Toπ₁ ≫
          Functor.whiskerRight e₁.hom (shiftFunctor D (1 : ℤ))).app X) ≅ T.obj X :=
  Triangle.isoMk _ _ (e₁.symm.app X) (e₂.symm.app X) (Iso.refl _)
    (comm_aux₁ (e₁.app X) (e₂.app X) (congr_app h X)) (Category.comp_id _)
    (comm_aux₃ (shiftFunctor D (1 : ℤ)) _ (e₁.app X))

/-- A functor `T` to distinguished triangles whose first two vertices are identified with `F` and
`G`, compatibly with `α`, gives a functorial cone of `α`: the third vertices of `T`. -/
noncomputable def ofTriangleFunctor (hT : ∀ X, T.obj X ∈ distTriang D) : FunctorialCone α where
  functor := T ⋙ Triangle.π₃
  mor₂ := e₂.inv ≫ Functor.whiskerLeft T Triangle.π₂Toπ₃
  mor₃ := Functor.whiskerLeft T Triangle.π₃Toπ₁ ≫
    Functor.whiskerRight e₁.hom (shiftFunctor D (1 : ℤ))
  distinguished X := isomorphic_distinguished _ (hT X) _ (ofTriangleFunctorIso T e₁ e₂ h X)

/-- The triangle of the functorial cone `ofTriangleFunctor` at `X` is isomorphic to `T.obj X`, by
the identifications of the first two vertices and the identity of the third. -/
noncomputable def ofTriangleFunctorTriangleIso (hT : ∀ X, T.obj X ∈ distTriang D) (X : C) :
    (ofTriangleFunctor T e₁ e₂ h hT).triangle X ≅ T.obj X :=
  ofTriangleFunctorIso T e₁ e₂ h X

@[simp]
theorem ofTriangleFunctorTriangleIso_hom_hom₁ (hT : ∀ X, T.obj X ∈ distTriang D) (X : C) :
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT X).hom.hom₁ = e₁.inv.app X :=
  rfl

@[simp]
theorem ofTriangleFunctorTriangleIso_hom_hom₂ (hT : ∀ X, T.obj X ∈ distTriang D) (X : C) :
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT X).hom.hom₂ = e₂.inv.app X :=
  rfl

@[simp]
theorem ofTriangleFunctorTriangleIso_hom_hom₃ (hT : ∀ X, T.obj X ∈ distTriang D) (X : C) :
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT X).hom.hom₃ = 𝟙 _ :=
  rfl

@[simp]
theorem ofTriangleFunctorTriangleIso_inv_hom₁ (hT : ∀ X, T.obj X ∈ distTriang D) (X : C) :
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT X).inv.hom₁ = e₁.hom.app X :=
  rfl

@[simp]
theorem ofTriangleFunctorTriangleIso_inv_hom₂ (hT : ∀ X, T.obj X ∈ distTriang D) (X : C) :
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT X).inv.hom₂ = e₂.hom.app X :=
  rfl

@[simp]
theorem ofTriangleFunctorTriangleIso_inv_hom₃ (hT : ∀ X, T.obj X ∈ distTriang D) (X : C) :
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT X).inv.hom₃ = 𝟙 _ :=
  rfl

end FunctorialCone

end Langlands.CategoryTheory
