import Langlands.CategoryTheory.FunctorialConeOfTriangle

/-!
# Twisting the transported triangles of a functorial cone

Let `H` be the functorial cone of a functor `T : C ⥤ Triangle D` to distinguished triangles
(`FunctorialCone.ofTriangleFunctor`), let `F X ⟶ G X ⟶ Z X ⟶ F X[1]` be a family of distinguished
triangles on the morphisms `α.app X`, and let `E : D ⥤ D` commute with the shift. For a morphism
of triangles `d : E(T X) ⟶ T X'` and a map `g : X₀ ⟶ X'`, the map
`FunctorialCone.ofTriangleFunctorTwist : Z X₀ ⟶ E(Z X)` is the transported map of `g` followed by
the inverse of the transported third component of `d`. Suppose that the image `E(T X)` is
distinguished, that the first two components of `d` are identified with isomorphisms
`m₁ : E(F X) ≅ F X'` and `m₂ : E(G X) ≅ G X'`, and that `g` is an isomorphism. Then the twist is an
isomorphism, and it is the third component of a morphism of triangles from the triangle of `X₀` to
the image under `E` of the triangle of `X`, with first components `F g ≫ m₁⁻¹` and `G g ≫ m₂⁻¹`
(`FunctorialCone.isIso_ofTriangleFunctorTwist_and_exists`).

The inverse is formed with `invOrZero`, the inverse of a morphism if it is an isomorphism and
zero otherwise, so that the map is defined without an invertibility hypothesis.
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

universe v₁ v₂ u₁ u₂

section InvOrZero

variable {𝒞 : Type*} [Category 𝒞] [HasZeroMorphisms 𝒞] {X Y : 𝒞}

open scoped Classical in
/-- The inverse of `g` if `g` is an isomorphism, and zero otherwise. -/
noncomputable def invOrZero (g : X ⟶ Y) : Y ⟶ X :=
  if hg : IsIso g then @inv _ _ _ _ g hg else 0

open scoped Classical in
theorem invOrZero_eq (g : X ⟶ Y) [hg : IsIso g] : invOrZero g = inv g := by
  simp [invOrZero, hg]

theorem isIso_invOrZero (g : X ⟶ Y) [IsIso g] : IsIso (invOrZero g) := by
  rw [invOrZero_eq]
  infer_instance

end InvOrZero

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D} {α : F ⟶ G}
  (T : C ⥤ Triangle D) (e₁ : T ⋙ Triangle.π₁ ≅ F) (e₂ : T ⋙ Triangle.π₂ ≅ G)
  (h : Functor.whiskerLeft T Triangle.π₁Toπ₂ ≫ e₂.hom = e₁.hom ≫ α)
  (hT : ∀ X, T.obj X ∈ distTriang D)
  {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)
  (E : D ⥤ D) [E.CommShift ℤ]

namespace FunctorialCone

/-- For a morphism of triangles `d : E(T X) ⟶ T X'` and a map `g : X₀ ⟶ X'`, the map
`Z X₀ ⟶ E(Z X)`: the transported map of `g` followed by the inverse (`invOrZero`) of the
transported third component of `d`. -/
noncomputable def ofTriangleFunctorTwist {X₀ X X' : C} (d : E.mapTriangle.obj (T.obj X) ⟶ T.obj X')
    (g : X₀ ⟶ X') : Z X₀ ⟶ E.obj (Z X) :=
  (ofTriangleFunctor T e₁ e₂ h hT).transportMap hd g ≫
    invOrZero ((ofTriangleFunctor T e₁ e₂ h hT).transportHom hd (ofTriangleFunctor T e₁ e₂ h hT)
      hd E d.hom₃)

/-- The conjugate of `d` by the isomorphisms `ofTriangleFunctorTriangleIso`: a morphism of
triangles from the image under `E` of the triangle of the functorial cone at `X` to its triangle
at `X'`. -/
noncomputable def ofTriangleFunctorConj {X X' : C} (d : E.mapTriangle.obj (T.obj X) ⟶ T.obj X') :
    E.mapTriangle.obj ((ofTriangleFunctor T e₁ e₂ h hT).triangle X) ⟶
      (ofTriangleFunctor T e₁ e₂ h hT).triangle X' :=
  E.mapTriangle.map (ofTriangleFunctorTriangleIso T e₁ e₂ h hT X).hom ≫ d ≫
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT X').inv

theorem ofTriangleFunctorConj_hom₁ {X X' : C} (d : E.mapTriangle.obj (T.obj X) ⟶ T.obj X') :
    (ofTriangleFunctorConj T e₁ e₂ h hT E d).hom₁ =
      E.map (e₁.inv.app X) ≫ d.hom₁ ≫ e₁.hom.app X' :=
  rfl

theorem ofTriangleFunctorConj_hom₂ {X X' : C} (d : E.mapTriangle.obj (T.obj X) ⟶ T.obj X') :
    (ofTriangleFunctorConj T e₁ e₂ h hT E d).hom₂ =
      E.map (e₂.inv.app X) ≫ d.hom₂ ≫ e₂.hom.app X' :=
  rfl

theorem ofTriangleFunctorConj_hom₃ {X X' : C} (d : E.mapTriangle.obj (T.obj X) ⟶ T.obj X') :
    (ofTriangleFunctorConj T e₁ e₂ h hT E d).hom₃ = d.hom₃ := by
  change E.map (𝟙 _) ≫ d.hom₃ ≫ 𝟙 _ = d.hom₃
  rw [E.map_id, id_comp, comp_id]

/-- The transported map of an isomorphism is an isomorphism. -/
theorem isIso_transportMap_of_isIso (H : FunctorialCone α) {X Y : C} (g : X ⟶ Y) [IsIso g] :
    IsIso (H.transportMap hd g) := by
  unfold FunctorialCone.transportMap
  infer_instance

/-- **Twists of transported triangles.** If the first two components of `d : E(T X) ⟶ T X'` are
identified with isomorphisms `m₁ : E(F X) ≅ F X'` and `m₂ : E(G X) ≅ G X'` through `e₁` and `e₂`,
and the image under `E` of `T X` is distinguished, then for every isomorphism `g : X₀ ⟶ X'` the
map `ofTriangleFunctorTwist` is an isomorphism, and it is the third component of a morphism of
triangles from the triangle of `X₀` to the image under `E` of the triangle of `X` whose first two
components are `F g ≫ m₁⁻¹` and `G g ≫ m₂⁻¹`. -/
theorem isIso_ofTriangleFunctorTwist_and_exists {X₀ X X' : C}
    (d : E.mapTriangle.obj (T.obj X) ⟶ T.obj X') (g : X₀ ⟶ X') [IsIso g]
    (hE : E.mapTriangle.obj (T.obj X) ∈ distTriang D)
    (m₁ : E.obj (F.obj X) ≅ F.obj X')
    (h₁ : d.hom₁ ≫ e₁.hom.app X' = E.map (e₁.hom.app X) ≫ m₁.hom)
    (m₂ : E.obj (G.obj X) ≅ G.obj X')
    (h₂ : d.hom₂ ≫ e₂.hom.app X' = E.map (e₂.hom.app X) ≫ m₂.hom) :
    IsIso (ofTriangleFunctorTwist T e₁ e₂ h hT hd E d g) ∧
      ∃ φ : Triangle.mk (α.app X₀) (v X₀) (w X₀) ⟶
          E.mapTriangle.obj (Triangle.mk (α.app X) (v X) (w X)),
        φ.hom₁ = F.map g ≫ m₁.inv ∧ φ.hom₂ = G.map g ≫ m₂.inv ∧
          φ.hom₃ = ofTriangleFunctorTwist T e₁ e₂ h hT hd E d g := by
  have c₁ : (ofTriangleFunctorConj T e₁ e₂ h hT E d).hom₁ = m₁.hom :=
    (ofTriangleFunctorConj_hom₁ T e₁ e₂ h hT E d).trans
      ((congrArg (E.map (e₁.inv.app X) ≫ ·) h₁).trans (by
        rw [← E.map_comp_assoc, Iso.inv_hom_id_app, E.map_id, id_comp]))
  have c₂ : (ofTriangleFunctorConj T e₁ e₂ h hT E d).hom₂ = m₂.hom :=
    (ofTriangleFunctorConj_hom₂ T e₁ e₂ h hT E d).trans
      ((congrArg (E.map (e₂.inv.app X) ≫ ·) h₂).trans (by
        rw [← E.map_comp_assoc, Iso.inv_hom_id_app, E.map_id, id_comp]))
  have hd₁ : IsIso d.hom₁ := by
    rw [(Iso.eq_comp_inv (e₁.app X')).2 h₁]
    exact Iso.isIso_hom ((E.mapIso (e₁.app X) ≪≫ m₁) ≪≫ (e₁.app X').symm)
  have hd₂ : IsIso d.hom₂ := by
    rw [(Iso.eq_comp_inv (e₂.app X')).2 h₂]
    exact Iso.isIso_hom ((E.mapIso (e₂.app X) ≪≫ m₂) ≪≫ (e₂.app X').symm)
  have hd₃ : @IsIso D _ (E.obj ((ofTriangleFunctor T e₁ e₂ h hT).functor.obj X))
      ((ofTriangleFunctor T e₁ e₂ h hT).functor.obj X') d.hom₃ :=
    isIso₃_of_isIso₁₂ d hE (hT X') hd₁ hd₂
  have ht : IsIso ((ofTriangleFunctor T e₁ e₂ h hT).transportHom hd (ofTriangleFunctor T e₁ e₂ h hT)
      hd E d.hom₃) :=
    (ofTriangleFunctor T e₁ e₂ h hT).isIso_transportHom hd (ofTriangleFunctor T e₁ e₂ h hT) hd E
      d.hom₃
  obtain ⟨a, ha₁, ha₂, ha₃⟩ := (ofTriangleFunctor T e₁ e₂ h hT).exists_triangleHom_transportMap hd g
  obtain ⟨b, hb₁, hb₂, hb₃⟩ := (ofTriangleFunctor T e₁ e₂ h hT).exists_mapTriangle_hom_transportHom
    hd (ofTriangleFunctor T e₁ e₂ h hT) hd E (ofTriangleFunctorConj T e₁ e₂ h hT E d)
  have hb₃' : b.hom₃ = (ofTriangleFunctor T e₁ e₂ h hT).transportHom hd
      (ofTriangleFunctor T e₁ e₂ h hT) hd E d.hom₃ :=
    hb₃.trans (congrArg _ (ofTriangleFunctorConj_hom₃ T e₁ e₂ h hT E d))
  have ib₁ : IsIso b.hom₁ := by
    rw [hb₁, c₁]
    exact Iso.isIso_hom m₁
  have ib₂ : IsIso b.hom₂ := by
    rw [hb₂, c₂]
    exact Iso.isIso_hom m₂
  have ib₃ : IsIso b.hom₃ := by
    rw [hb₃']
    exact ht
  refine ⟨?_, a ≫ (Triangle.isoMk _ _ (asIso b.hom₁) (asIso b.hom₂) (asIso b.hom₃) b.comm₁ b.comm₂
    b.comm₃).inv, ?_, ?_, ?_⟩
  · have := isIso_transportMap_of_isIso hd (ofTriangleFunctor T e₁ e₂ h hT) g
    have := isIso_invOrZero ((ofTriangleFunctor T e₁ e₂ h hT).transportHom hd
      (ofTriangleFunctor T e₁ e₂ h hT) hd E d.hom₃)
    unfold ofTriangleFunctorTwist
    infer_instance
  · show a.hom₁ ≫ inv b.hom₁ = F.map g ≫ m₁.inv
    have e : inv b.hom₁ = m₁.inv := IsIso.inv_eq_of_hom_inv_id (by
      rw [hb₁, c₁]
      exact m₁.hom_inv_id)
    exact (congrArg (· ≫ inv b.hom₁) ha₁).trans (congrArg (F.map g ≫ ·) e)
  · show a.hom₂ ≫ inv b.hom₂ = G.map g ≫ m₂.inv
    have e : inv b.hom₂ = m₂.inv := IsIso.inv_eq_of_hom_inv_id (by
      rw [hb₂, c₂]
      exact m₂.hom_inv_id)
    exact (congrArg (· ≫ inv b.hom₂) ha₂).trans (congrArg (G.map g ≫ ·) e)
  · show a.hom₃ ≫ inv b.hom₃ = (ofTriangleFunctor T e₁ e₂ h hT).transportMap hd g ≫
      invOrZero ((ofTriangleFunctor T e₁ e₂ h hT).transportHom hd (ofTriangleFunctor T e₁ e₂ h hT)
        hd E d.hom₃)
    have e : inv b.hom₃ = invOrZero ((ofTriangleFunctor T e₁ e₂ h hT).transportHom hd
        (ofTriangleFunctor T e₁ e₂ h hT) hd E d.hom₃) := by
      rw [invOrZero_eq]
      exact IsIso.inv_eq_of_hom_inv_id (by
        rw [hb₃']
        exact IsIso.hom_inv_id _)
    exact (congrArg (· ≫ inv b.hom₃) ha₃).trans
      (congrArg ((ofTriangleFunctor T e₁ e₂ h hT).transportMap hd g ≫ ·) e)

end FunctorialCone

end Langlands.CategoryTheory
