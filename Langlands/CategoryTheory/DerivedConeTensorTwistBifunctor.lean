import Langlands.CategoryTheory.DerivedConeTensorTwistCoefficient

/-!
# Tensor twists along a functor with a tensor comparison

`tensorTwist_coefficient_tensorIso` specializes `tensorTwist_coefficient` to the case where the
maps `L(A ⊗ Λ Y) ⟶ L A ⊗ L(Λ Y)` are the components of a natural transformation of bifunctors,
such as the tensor comparison of a monoidal functor. The module also records three elementary
identities between composites of tensor products of morphisms and third components of
triangle morphisms, in the shapes used when these twists are compared along coefficient changes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace Langlands.DerivedTensorCone

/-- If `a ≫ b = p ≫ e₁ ≫ e₂ ≫ (v₁ ⊗ v₂)` and `u₁`, `u₂` are retractions of `v₁`, `v₂`, then
`a ≫ b ≫ (u₁ ⊗ (u₂ ≫ g)) = p ≫ e ≫ d'` whenever `e = e₁ ≫ e₃` and
`e₃ ≫ d' = e₂ ≫ (Fx ◁ g)`. -/
theorem comp_tensorHom_comp_eq_of_eq {D : Type*} [Category D] [MonoidalCategory D]
    {T T' S₁ S₂ P Q R Fx Fy Fy' : D} (a : T ⟶ T') (b : T' ⟶ S₁ ⊗ S₂) (p : T ⟶ P) (e₁ : P ⟶ Q)
    (e₂ : Q ⟶ Fx ⊗ Fy) (e₃ : Q ⟶ R) (e : P ⟶ R) (d' : R ⟶ Fx ⊗ Fy') (v₁ : Fx ⟶ S₁)
    (v₂ : Fy ⟶ S₂) (u₁ : S₁ ⟶ Fx) (u₂ : S₂ ⟶ Fy) (g : Fy ⟶ Fy')
    (H : a ≫ b = p ≫ e₁ ≫ e₂ ≫ (v₁ ⊗ₘ v₂)) (h₁ : v₁ ≫ u₁ = 𝟙 _) (h₂ : v₂ ≫ u₂ = 𝟙 _)
    (hm : e = e₁ ≫ e₃) (hn : e₃ ≫ d' = e₂ ≫ (Fx ◁ g)) :
    a ≫ b ≫ (u₁ ⊗ₘ (u₂ ≫ g)) = p ≫ e ≫ d' := by
  rw [← Category.assoc, H, hm]
  simp only [Category.assoc, tensorHom_comp_tensorHom, h₁, reassoc_of% h₂, id_tensorHom, hn]

/-- For a natural transformation `η : T ⋙ L.mapTriangle ⟶ E ⋙ T'` of triangle-valued functors,
if `E g ≫ c₁ ≫ c₂ = c₀₁ ≫ c₀₂ ≫ g'`, then `L(T g)₃ ≫ η₃ ≫ T'(c₁ ≫ c₂)₃` equals
`(η₃ ≫ T'(c₀₁ ≫ c₀₂)₃) ≫ T'(g')₃`. -/
theorem map_hom₃_comp_app_hom₃_comp_eq {C C' D D' : Type*} [Category C] [Category C']
    [Category D] [Category D'] [HasShift D ℤ] [HasShift D' ℤ] {L : D ⥤ D'} [L.CommShift ℤ]
    {T : C ⥤ Triangle D} {E : C ⥤ C'} {T' : C' ⥤ Triangle D'} (η : T ⋙ L.mapTriangle ⟶ E ⋙ T')
    {x₀ y : C} {x₁ x₀' y₁ y' : C'} (g : x₀ ⟶ y) (c₁ : E.obj y ⟶ y₁) (c₂ : y₁ ⟶ y')
    (c₀₁ : E.obj x₀ ⟶ x₁) (c₀₂ : x₁ ⟶ x₀') (g' : x₀' ⟶ y')
    (h : E.map g ≫ c₁ ≫ c₂ = c₀₁ ≫ c₀₂ ≫ g') :
    L.map (T.map g).hom₃ ≫ (η.app y).hom₃ ≫ (T'.map (c₁ ≫ c₂)).hom₃ =
      ((η.app x₀).hom₃ ≫ (T'.map (c₀₁ ≫ c₀₂)).hom₃) ≫ (T'.map g').hom₃ := by
  have hn := congrArg TriangleMorphism.hom₃ (η.naturality g)
  simp only [Functor.comp_map, Pretriangulated.comp_hom₃, Functor.mapTriangle_map_hom₃] at hn
  rw [reassoc_of% hn, ← Pretriangulated.comp_hom₃, ← T'.map_comp, h]
  simp only [Category.assoc, Functor.map_comp, Pretriangulated.comp_hom₃]

/-- If `e ≫ f ≫ t₁ = m ≫ (x ⊗ y) ≫ d₁`, `(x' ⊗ y') ≫ d₂ = d₁ ≫ t₂` and `t = t₁ ≫ t₂`, then
`m ≫ ((x ≫ x') ⊗ (y ≫ y')) ≫ d₂ = e ≫ f ≫ t`. -/
theorem comp_tensorHom_comp_comp_eq {D : Type*} [Category D] [MonoidalCategory D]
    {A P₁ P₂ Q₁ Q₂ Q₁' Q₂' R₀ R₁ R₃ E₁ : D} (m : A ⟶ P₁ ⊗ P₂) (x : P₁ ⟶ Q₁) (y : P₂ ⟶ Q₂)
    (x' : Q₁ ⟶ Q₁') (y' : Q₂ ⟶ Q₂') (d₁ : Q₁ ⊗ Q₂ ⟶ R₁) (d₂ : Q₁' ⊗ Q₂' ⟶ R₃) (e : A ⟶ E₁)
    (f : E₁ ⟶ R₀) (t₁ : R₀ ⟶ R₁) (t₂ : R₁ ⟶ R₃) (t : R₀ ⟶ R₃)
    (hM : e ≫ f ≫ t₁ = m ≫ (x ⊗ₘ y) ≫ d₁) (hN : (x' ⊗ₘ y') ≫ d₂ = d₁ ≫ t₂)
    (ht : t = t₁ ≫ t₂) :
    m ≫ ((x ≫ x') ⊗ₘ (y ≫ y')) ≫ d₂ = e ≫ f ≫ t := by
  rw [ht, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc, hN]
  rw [reassoc_of% hM]

section TensorIso

universe w₁ v₁ u₁ w₁' v₁' u₁' w₂ v₂ u₂ w₂' v₂' u₂'

variable {D : Type u₁'} [Category.{v₁'} D] [MonoidalCategory D]
  {D₂ : Type u₂'} [Category.{v₂'} D₂] [MonoidalCategory D₂]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [IsGrothendieckAbelian.{v₁} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian D] [IsGrothendieckAbelian.{v₁'} D]
  [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [IsGrothendieckAbelian.{v₂} C₂]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂] [MonoidalClosed C₂] [BraidedCategory C₂]
  [Abelian D₂] [IsGrothendieckAbelian.{v₂'} D₂]
  [MonoidalPreadditive D₂] [MonoidalClosed D₂] [BraidedCategory D₂]

attribute [local instance] hasColimitsOfSize_derivedConeTensorTwistCoefficient_C
  hasColimitsOfSize_derivedConeTensorTwistCoefficient_D
  hasColimitsOfSize_derivedConeTensorTwistCoefficient_C₂
  hasColimitsOfSize_derivedConeTensorTwistCoefficient_D₂

variable {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G}
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₁'} D] [Abelian.HasFunctorialFlatResolution D]
  [Abelian.HasFunctorialFlatResolution C] {Λ : DerivedCategory C ⥤ DerivedCategory D}
  {F' G' : DerivedCategory C ⥤ DerivedCategory D} {α : F' ⟶ G'}
  (e₁ : DerivedCone.derivedConeTriangle τ ⋙ Triangle.π₁ ≅ F')
  (e₂ : DerivedCone.derivedConeTriangle τ ⋙ Triangle.π₂ ≅ G')
  (hα : Functor.whiskerLeft (DerivedCone.derivedConeTriangle τ) Triangle.π₁Toπ₂ ≫ e₂.hom =
    e₁.hom ≫ α)
  {Z : DerivedCategory C → DerivedCategory D} {v : ∀ X, G'.obj X ⟶ Z X}
  {w : ∀ X, Z X ⟶ (F'.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang (DerivedCategory D))
  {F₂ G₂ : C₂ ⥤ D₂} [F₂.Additive] [G₂.Additive] {τ₂ : F₂ ⟶ G₂}
  [HasDerivedCategory.{w₂} C₂] [HasDerivedCategory.{w₂'} D₂]
  [Abelian.HasFunctorialFlatResolution D₂] [Abelian.HasFunctorialFlatResolution C₂]
  {Λ₂ : DerivedCategory C₂ ⥤ DerivedCategory D₂}
  {F₂' G₂' : DerivedCategory C₂ ⥤ DerivedCategory D₂} {α₂ : F₂' ⟶ G₂'}
  (e₁₂ : DerivedCone.derivedConeTriangle τ₂ ⋙ Triangle.π₁ ≅ F₂')
  (e₂₂ : DerivedCone.derivedConeTriangle τ₂ ⋙ Triangle.π₂ ≅ G₂')
  (hα₂ : Functor.whiskerLeft (DerivedCone.derivedConeTriangle τ₂) Triangle.π₁Toπ₂ ≫ e₂₂.hom =
    e₁₂.hom ≫ α₂)
  {Z₂ : DerivedCategory C₂ → DerivedCategory D₂} {v₂ : ∀ X, G₂'.obj X ⟶ Z₂ X}
  {w₂ : ∀ X, Z₂ X ⟶ (F₂'.obj X)⟦(1 : ℤ)⟧}
  (hd₂ : ∀ X, Triangle.mk (α₂.app X) (v₂ X) (w₂ X) ∈ distTriang (DerivedCategory D₂))

/-- `tensorTwist_coefficient` for maps `m A = ψ(A, Λ Y) : L(A ⊗ Λ Y) ⟶ L A ⊗ L(Λ Y)` given by a
natural transformation `ψ` of bifunctors, such as the tensor comparison of a monoidal functor `L`;
their naturality in `A` is that of `ψ`. -/
theorem tensorTwist_coefficient_tensorIso (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    (θ₂ : sourceBifunctor τ₂ Λ₂ ⟶ targetBifunctor τ₂)
    {X₀ : DerivedCategory C} (X Y : DerivedCategory C) (g : X₀ ⟶ X ⊗ Y)
    {X₀' : DerivedCategory C₂} (X' Y' : DerivedCategory C₂) (g' : X₀' ⟶ X' ⊗ Y')
    (L : DerivedCategory D ⥤ DerivedCategory D₂)
    (ψ : (Functor.postcompose₂.obj L).obj (curriedTensor (DerivedCategory D)) ⟶
      (((Functor.whiskeringLeft₂ (DerivedCategory D₂)).obj L).obj L).obj
        (curriedTensor (DerivedCategory D₂)))
    (s : L.obj (Λ.obj Y) ⟶ Λ₂.obj Y')
    (a₀ : L.obj ((DerivedCone.derivedConeTriangle τ).obj X₀).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ₂).obj X₀').obj₃)
    (a : L.obj ((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ₂).obj X').obj₃)
    (a' : L.obj ((DerivedCone.derivedConeTriangle τ).obj (X ⊗ Y)).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ₂).obj (X' ⊗ Y')).obj₃)
    (hg : L.map ((DerivedCone.derivedConeTriangle τ).map g).hom₃ ≫ a' =
      a₀ ≫ ((DerivedCone.derivedConeTriangle τ₂).map g').hom₃)
    (hd' : (ψ.app ((DerivedCone.derivedConeTriangle τ).obj X).obj₃).app (Λ.obj Y) ≫ (a ⊗ₘ s) ≫
        ((θ₂.app X').app Y').hom₃ = L.map ((θ.app X).app Y).hom₃ ≫ a')
    (hθ : IsIso ((θ.app X).app Y).hom₃) (hθ₂ : IsIso ((θ₂.app X').app Y').hom₃) :
    L.map (tensorTwist e₁ e₂ hα hd θ X Y g) ≫ (ψ.app (Z X)).app (Λ.obj Y) ≫
        ((Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
            (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα
            (DerivedCone.derivedConeTriangle_distinguished τ)).transportHom hd
          (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
            (DerivedCone.derivedConeTriangle τ₂) e₁₂ e₂₂ hα₂
            (DerivedCone.derivedConeTriangle_distinguished τ₂)) hd₂ L a ⊗ₘ s) =
      (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
            (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα
            (DerivedCone.derivedConeTriangle_distinguished τ)).transportHom hd
          (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
            (DerivedCone.derivedConeTriangle τ₂) e₁₂ e₂₂ hα₂
            (DerivedCone.derivedConeTriangle_distinguished τ₂)) hd₂ L a₀ ≫
        tensorTwist e₁₂ e₂₂ hα₂ hd₂ θ₂ X' Y' g' :=
  tensorTwist_coefficient e₁ e₂ hα hd e₁₂ e₂₂ hα₂ hd₂ θ θ₂ X Y g X' Y' g' L
    (fun A ↦ (ψ.app A).app (Λ.obj Y))
    (fun f ↦ NatTrans.congr_app (ψ.naturality f) (Λ.obj Y)) s a₀ a a' hg hd' hθ hθ₂

end TensorIso

end Langlands.DerivedTensorCone
