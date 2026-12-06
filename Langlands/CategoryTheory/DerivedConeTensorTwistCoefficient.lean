import Langlands.CategoryTheory.DerivedConeTensorTwistIntertwining

/-!
# Twists of transported triangles along a functor between two cone systems

For functorial cones `H` over `C ⥤ D` and `H'` over `C' ⥤ D'` and a functor `L : D ⥤ D'`, the
twist `transportMap g ≫ invOrZero (transportHom E δ)` of `H` and the twist of `H'` are
intertwined by the transported maps along `L`
(`FunctorialCone.transportMap_comp_invOrZero_coefficient`). For derived cone triangles twisted by
tensor products this gives `tensorTwist_coefficient`.
-/

noncomputable section

universe w v u w' v' u' w₂ v₂ u₂ w₂' v₂' u₂'

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category

namespace FunctorialCone

universe vc uc vd ud vc' uc' vd' ud'

variable {C : Type uc} [Category.{vc} C] {D : Type ud} [Category.{vd} D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D} {α : F ⟶ G}
  {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)
  {C' : Type uc'} [Category.{vc'} C'] {D' : Type ud'} [Category.{vd'} D'] [Preadditive D']
  [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {F' G' : C' ⥤ D'} {α' : F' ⟶ G'}
  {Z' : C' → D'} {v' : ∀ X, G'.obj X ⟶ Z' X} {w' : ∀ X, Z' X ⟶ (F'.obj X)⟦(1 : ℤ)⟧}
  (hd' : ∀ X, Triangle.mk (α'.app X) (v' X) (w' X) ∈ distTriang D')

/-- **Intertwining of transported twists along a functor.** Let `H`, `H'` be functorial cones,
`E : D ⥤ D`, `E' : D' ⥤ D'` and `L : D ⥤ D'` functors with a natural transformation
`η : E ⋙ L ⟶ L ⋙ E'`, `δ : E(H X) ⟶ H X'` and `δ' : E'(H' Y) ⟶ H' Y'` isomorphisms,
`g : X₀ ⟶ X'`, `g' : Y₀ ⟶ Y'` maps and `a₀`, `a`, `a'` maps `L(H -) ⟶ H'(-)` at `(X₀, Y₀)`,
`(X, Y)` and `(X', Y')`. If `H g` and `H' g'` intertwine `a₀` with `a'`, and `δ` and `δ'`
intertwine `η ≫ E'(a)` with `a'`, then the twist of `H` along `g` and `δ` and the twist of `H'`
along `g'` and `δ'` intertwine the transported maps of `a₀` and `a`. -/
theorem transportMap_comp_invOrZero_coefficient (H : FunctorialCone α) (H' : FunctorialCone α')
    (E : D ⥤ D) (E' : D' ⥤ D') (L : D ⥤ D') (η : E ⋙ L ⟶ L ⋙ E') {X₀ X X' : C} {Y₀ Y Y' : C'}
    (δ : E.obj (H.functor.obj X) ⟶ H.functor.obj X') [hδi : IsIso δ]
    (δ' : E'.obj (H'.functor.obj Y) ⟶ H'.functor.obj Y') [hδi' : IsIso δ']
    (g : X₀ ⟶ X') (g' : Y₀ ⟶ Y')
    (a₀ : L.obj (H.functor.obj X₀) ⟶ H'.functor.obj Y₀)
    (a : L.obj (H.functor.obj X) ⟶ H'.functor.obj Y)
    (a' : L.obj (H.functor.obj X') ⟶ H'.functor.obj Y')
    (hg : L.map (H.functor.map g) ≫ a' = a₀ ≫ H'.functor.map g')
    (hδ : η.app (H.functor.obj X) ≫ E'.map a ≫ δ' = L.map δ ≫ a') :
    L.map (H.transportMap hd g ≫ invOrZero (H.transportHom hd H hd E δ)) ≫ η.app (Z X) ≫
        E'.map (H.transportHom hd H' hd' L a) =
      H.transportHom hd H' hd' L a₀ ≫ H'.transportMap hd' g' ≫
        invOrZero (H'.transportHom hd' H' hd' E' δ') := by
  have h₁ : η.app (Z X) ≫ E'.map (H.transportHom hd H' hd' L a) ≫
      H'.transportHom hd' H' hd' E' δ' =
      L.map (H.transportHom hd H hd E δ) ≫ H.transportHom hd H' hd' L a' := by
    have hn := η.naturality (H.thirdIso (hd X)).hom
    simp only [Functor.comp_map] at hn
    simp only [FunctorialCone.transportHom, Functor.map_comp, Category.assoc]
    rw [← E'.map_comp_assoc (H'.thirdIso (hd' Y)).inv, Iso.inv_hom_id, E'.map_id,
      Category.id_comp, ← L.map_comp_assoc (H.thirdIso (hd X')).inv, Iso.inv_hom_id, L.map_id,
      Category.id_comp, ← reassoc_of% hn, reassoc_of% hδ]
  have h₂ := H.transportHom_naturality hd H' hd' L g g' a₀ a' hg
  have : IsIso (H.transportHom hd H hd E δ) := H.isIso_transportHom hd H hd E δ
  have : IsIso (H'.transportHom hd' H' hd' E' δ') := H'.isIso_transportHom hd' H' hd' E' δ'
  have h₁' : η.app (Z X) ≫ E'.map (H.transportHom hd H' hd' L a) =
      L.map (H.transportHom hd H hd E δ) ≫ H.transportHom hd H' hd' L a' ≫
        inv (H'.transportHom hd' H' hd' E' δ') := by
    rw [← reassoc_of% h₁, IsIso.hom_inv_id, Category.comp_id]
  rw [invOrZero_eq, invOrZero_eq, h₁']
  simp only [Functor.map_comp, Category.assoc]
  rw [← L.map_comp_assoc (inv (H.transportHom hd H hd E δ)), IsIso.inv_hom_id, L.map_id,
    Category.id_comp, reassoc_of% h₂]

end FunctorialCone

end Langlands.CategoryTheory

namespace Langlands.DerivedTensorCone

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {D₂ : Type u₂'} [Category.{v₂'} D₂] [MonoidalCategory D₂]

/-- For a functor `L`, maps `m A : L(A ⊗ M) ⟶ L(A) ⊗ N` natural in `A` and `s : N ⟶ M'`, the
natural transformation `L(- ⊗ M) ⟶ L(-) ⊗ M'` given by `m` followed by `L(-) ◁ s`. -/
@[simps]
def tensorRightCoefficient (L : D ⥤ D₂) (M : D) {N M' : D₂} (m : ∀ A, L.obj (A ⊗ M) ⟶ L.obj A ⊗ N)
    (hm : ∀ {A B : D} (f : A ⟶ B), L.map (f ▷ M) ≫ m B = m A ≫ L.map f ▷ N) (s : N ⟶ M') :
    (curriedTensor D).flip.obj M ⋙ L ⟶ L ⋙ (curriedTensor D₂).flip.obj M' where
  app A := m A ≫ L.obj A ◁ s
  naturality A B f := by
    change L.map (f ▷ M) ≫ m B ≫ L.obj B ◁ s = (m A ≫ L.obj A ◁ s) ≫ L.map f ▷ M'
    rw [reassoc_of% (hm f), Category.assoc, whisker_exchange]

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [IsGrothendieckAbelian.{v₂} C₂]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂] [MonoidalClosed C₂] [BraidedCategory C₂]
  [Abelian D₂] [IsGrothendieckAbelian.{v₂'} D₂]
  [MonoidalPreadditive D₂] [MonoidalClosed D₂] [BraidedCategory D₂]

local instance hasColimitsOfSize_derivedConeTensorTwistCoefficient_C :
    HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_derivedConeTensorTwistCoefficient_D :
    HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

local instance hasColimitsOfSize_derivedConeTensorTwistCoefficient_C₂ :
    HasColimitsOfSize.{0, 0} C₂ :=
  hasColimitsOfSizeShrink C₂

local instance hasColimitsOfSize_derivedConeTensorTwistCoefficient_D₂ :
    HasColimitsOfSize.{0, 0} D₂ :=
  hasColimitsOfSizeShrink D₂

variable {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G}
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [Abelian.HasFunctorialFlatResolution D]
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

/-- **Tensor twists along a functor between two cone systems.** Let `L : D(D) ⥤ D(D₂)` be a
functor with maps `m A : L(A ⊗ Λ Y) ⟶ L(A) ⊗ N` natural in `A`, let `s : N ⟶ Λ₂ Y'`, and let
`a₀`, `a`, `a'` be maps from `L` of the third vertices of the derived cone triangles of `τ` at
`X₀`, `X` and `X ⊗ Y` to those of `τ₂` at `X₀'`, `X'` and `X' ⊗ Y'`. Suppose that the third
components of `θ` at `(X, Y)` and of `θ₂` at `(X', Y')` are isomorphisms, that `g` and `g'`
intertwine `a₀` with `a'`, and that `m ≫ (a ⊗ s)` and `a'` are intertwined by these third
components. Then the twists `tensorTwist … θ X Y g` and `tensorTwist … θ₂ X' Y' g'` intertwine
the transported maps of `a₀` and `m ≫ (transported a ⊗ s)`. -/
theorem tensorTwist_coefficient (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    (θ₂ : sourceBifunctor τ₂ Λ₂ ⟶ targetBifunctor τ₂)
    {X₀ : DerivedCategory C} (X Y : DerivedCategory C) (g : X₀ ⟶ X ⊗ Y)
    {X₀' : DerivedCategory C₂} (X' Y' : DerivedCategory C₂) (g' : X₀' ⟶ X' ⊗ Y')
    (L : DerivedCategory D ⥤ DerivedCategory D₂) {N : DerivedCategory D₂}
    (m : ∀ A, L.obj (A ⊗ Λ.obj Y) ⟶ L.obj A ⊗ N)
    (hm : ∀ {A B : DerivedCategory D} (f : A ⟶ B), L.map (f ▷ Λ.obj Y) ≫ m B = m A ≫ L.map f ▷ N)
    (s : N ⟶ Λ₂.obj Y')
    (a₀ : L.obj ((DerivedCone.derivedConeTriangle τ).obj X₀).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ₂).obj X₀').obj₃)
    (a : L.obj ((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ₂).obj X').obj₃)
    (a' : L.obj ((DerivedCone.derivedConeTriangle τ).obj (X ⊗ Y)).obj₃ ⟶
      ((DerivedCone.derivedConeTriangle τ₂).obj (X' ⊗ Y')).obj₃)
    (hg : L.map ((DerivedCone.derivedConeTriangle τ).map g).hom₃ ≫ a' =
      a₀ ≫ ((DerivedCone.derivedConeTriangle τ₂).map g').hom₃)
    (hd' : m ((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ≫ (a ⊗ₘ s) ≫
        ((θ₂.app X').app Y').hom₃ = L.map ((θ.app X).app Y).hom₃ ≫ a')
    (hθ : IsIso ((θ.app X).app Y).hom₃) (hθ₂ : IsIso ((θ₂.app X').app Y').hom₃) :
    L.map (tensorTwist e₁ e₂ hα hd θ X Y g) ≫ m (Z X) ≫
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
        tensorTwist e₁₂ e₂₂ hα₂ hd₂ θ₂ X' Y' g' := by
  have hI : IsIso (tensorTriangleApp θ X Y).hom₃ := hθ
  have hI₂ : IsIso (tensorTriangleApp θ₂ X' Y').hom₃ := hθ₂
  have hd'' : (tensorRightCoefficient L (Λ.obj Y) m hm s).app
        ((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ≫
      ((curriedTensor (DerivedCategory D₂)).flip.obj (Λ₂.obj Y')).map a ≫
        (tensorTriangleApp θ₂ X' Y').hom₃ = L.map (tensorTriangleApp θ X Y).hom₃ ≫ a' := by
    refine Eq.trans ?_ hd'
    rw [tensorRightCoefficient_app, Category.assoc, tensorHom_def']
    refine congrArg (_ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm
  have key := Langlands.CategoryTheory.FunctorialCone.transportMap_comp_invOrZero_coefficient hd hd₂
    (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
      (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα
      (DerivedCone.derivedConeTriangle_distinguished τ))
    (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor
      (DerivedCone.derivedConeTriangle τ₂) e₁₂ e₂₂ hα₂
      (DerivedCone.derivedConeTriangle_distinguished τ₂))
    ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y))
    ((curriedTensor (DerivedCategory D₂)).flip.obj (Λ₂.obj Y')) L
    (tensorRightCoefficient L (Λ.obj Y) m hm s) (tensorTriangleApp θ X Y).hom₃
    (tensorTriangleApp θ₂ X' Y').hom₃ (hδi := hI) (hδi' := hI₂) g g' a₀ a a' hg hd''
  rw [tensorRightCoefficient_app, Category.assoc] at key
  rw [tensorHom_def']
  exact key

end Langlands.DerivedTensorCone
