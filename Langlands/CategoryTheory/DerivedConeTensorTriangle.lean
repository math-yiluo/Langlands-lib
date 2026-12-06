import Langlands.CategoryTheory.DerivedConeTensor
import Langlands.CategoryTheory.FunctorialConeTwist

/-!
# Components of comparisons of derived cone triangles with tensor products

For a natural transformation `θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ` (for instance
`derivedConeTensorHom`), the component at objects `X` and `Y` of the derived category is a morphism
of triangles `T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)`, where `T` is the derived cone triangle of `τ`. This file
records it with its source written as the image of `T(X)` under the triangulated functor
`- ⊗ Λ(Y)` (`tensorTriangleApp`), and its components.

When the first two vertices of the derived cone triangles are identified with functors `F'` and
`G'` and their cones with the third vertices `Z X` of distinguished triangles on a transformation
`α : F' ⟶ G'`, a map `g : X₀ ⟶ X ⊗ Y` gives the map `tensorTwist : Z X₀ ⟶ Z X ⊗ Λ(Y)`
(`FunctorialCone.ofTriangleFunctorTwist` for the functor `- ⊗ Λ(Y)`). If `g` is an isomorphism and
the first two components of `θ` at `(X, Y)` are isomorphisms `m₁`, `m₂`, then `tensorTwist` is an
isomorphism and the third component of a morphism of triangles with first components
`F' g ≫ m₁⁻¹` and `G' g ≫ m₂⁻¹` (`isIso_tensorTwist_and_exists`), whose commutation equations are
also stated on their own (`isIso_tensorTwist_and_comm`).
-/

noncomputable section

universe w v u w' v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]

local instance hasColimitsOfSize_derivedConeTensorTriangle_C : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_derivedConeTensorTriangle_D : HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

variable {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G}
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [Abelian.HasFunctorialFlatResolution D]
  [Abelian.HasFunctorialFlatResolution C] {Λ : DerivedCategory C ⥤ DerivedCategory D}

/-- The component at `X` and `Y` of a natural transformation `θ : sourceBifunctor τ Λ ⟶
targetBifunctor τ`, as a morphism from the image of the derived cone triangle `T(X)` under
`- ⊗ Λ(Y)` to the derived cone triangle `T(X ⊗ Y)`. -/
def tensorTriangleApp (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ) (X Y : DerivedCategory C) :
    ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)).mapTriangle.obj
        ((DerivedCone.derivedConeTriangle τ).obj X) ⟶
      (DerivedCone.derivedConeTriangle τ).obj (X ⊗ Y) :=
  (θ.app X).app Y

theorem tensorTriangleApp_hom₁ (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    (X Y : DerivedCategory C) : (tensorTriangleApp θ X Y).hom₁ = ((θ.app X).app Y).hom₁ :=
  rfl

theorem tensorTriangleApp_hom₂ (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    (X Y : DerivedCategory C) : (tensorTriangleApp θ X Y).hom₂ = ((θ.app X).app Y).hom₂ :=
  rfl

theorem tensorTriangleApp_hom₃ (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    (X Y : DerivedCategory C) : (tensorTriangleApp θ X Y).hom₃ = ((θ.app X).app Y).hom₃ :=
  rfl

section Twist

variable {F' G' : DerivedCategory C ⥤ DerivedCategory D} {α : F' ⟶ G'}
  (e₁ : DerivedCone.derivedConeTriangle τ ⋙ Triangle.π₁ ≅ F')
  (e₂ : DerivedCone.derivedConeTriangle τ ⋙ Triangle.π₂ ≅ G')
  (hα : Functor.whiskerLeft (DerivedCone.derivedConeTriangle τ) Triangle.π₁Toπ₂ ≫ e₂.hom =
    e₁.hom ≫ α)
  {Z : DerivedCategory C → DerivedCategory D} {v : ∀ X, G'.obj X ⟶ Z X}
  {w : ∀ X, Z X ⟶ (F'.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang (DerivedCategory D))

/-- For a natural transformation `θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ`, identifications
`e₁`, `e₂` of the first two vertices of the derived cone triangles of `τ` with functors `F'` and
`G'`, distinguished triangles `F' X ⟶ G' X ⟶ Z X ⟶ F' X[1]` on the morphisms `α.app X`, and a
map `g : X₀ ⟶ X ⊗ Y`, the map `Z X₀ ⟶ Z X ⊗ Λ(Y)`:
`FunctorialCone.ofTriangleFunctorTwist` for the functor `- ⊗ Λ(Y)` and the morphism of triangles
`tensorTriangleApp θ X Y`. -/
def tensorTwist (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ) {X₀ : DerivedCategory C}
    (X Y : DerivedCategory C) (g : X₀ ⟶ X ⊗ Y) : Z X₀ ⟶ Z X ⊗ Λ.obj Y :=
  Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctorTwist
    (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα (DerivedCone.derivedConeTriangle_distinguished τ)
    hd ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)) (tensorTriangleApp θ X Y) g

/-- If the first two components of `θ` at `(X, Y)` are identified through `e₁` and `e₂` with
isomorphisms `m₁ : F' X ⊗ Λ(Y) ≅ F'(X ⊗ Y)` and `m₂ : G' X ⊗ Λ(Y) ≅ G'(X ⊗ Y)`, then for every
isomorphism `g : X₀ ≅ X ⊗ Y` the map `tensorTwist` at `g.hom` is an isomorphism, and it is the third
component of a morphism of triangles from the triangle of `X₀` to the image under `- ⊗ Λ(Y)` of
the triangle of `X`, with first components `F' g ≫ m₁⁻¹` and `G' g ≫ m₂⁻¹`. -/
theorem isIso_tensorTwist_and_exists (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    {X₀ : DerivedCategory C} (X Y : DerivedCategory C) (g : X₀ ≅ X ⊗ Y)
    (m₁ : F'.obj X ⊗ Λ.obj Y ≅ F'.obj (X ⊗ Y)) (m₂ : G'.obj X ⊗ Λ.obj Y ≅ G'.obj (X ⊗ Y))
    (h₁ : ((θ.app X).app Y).hom₁ ≫ e₁.hom.app (X ⊗ Y) = e₁.hom.app X ▷ Λ.obj Y ≫ m₁.hom)
    (h₂ : ((θ.app X).app Y).hom₂ ≫ e₂.hom.app (X ⊗ Y) = e₂.hom.app X ▷ Λ.obj Y ≫ m₂.hom) :
    IsIso (tensorTwist e₁ e₂ hα hd θ X Y g.hom) ∧
      ∃ φ : Triangle.mk (α.app X₀) (v X₀) (w X₀) ⟶
          ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)).mapTriangle.obj
            (Triangle.mk (α.app X) (v X) (w X)),
        φ.hom₁ = F'.map g.hom ≫ m₁.inv ∧ φ.hom₂ = G'.map g.hom ≫ m₂.inv ∧
          φ.hom₃ = tensorTwist e₁ e₂ hα hd θ X Y g.hom :=
  Langlands.CategoryTheory.FunctorialCone.isIso_ofTriangleFunctorTwist_and_exists
    (DerivedCone.derivedConeTriangle τ) e₁ e₂ hα (DerivedCone.derivedConeTriangle_distinguished τ)
    hd ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)) (tensorTriangleApp θ X Y) g.hom
    (Functor.map_distinguished _ _ (DerivedCone.derivedConeTriangle_distinguished τ X)) m₁ h₁ m₂ h₂

/-- Under the hypotheses of `isIso_tensorTwist_and_exists`, the map `tensorTwist` at `g.hom` is an
isomorphism, and together with `F' g ≫ m₁⁻¹` and `G' g ≫ m₂⁻¹` it commutes with the three arrows of
the triangle of `X₀` and of the image under `- ⊗ Λ(Y)` of the triangle of `X`. -/
theorem isIso_tensorTwist_and_comm (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    {X₀ : DerivedCategory C} (X Y : DerivedCategory C) (g : X₀ ≅ X ⊗ Y)
    (m₁ : F'.obj X ⊗ Λ.obj Y ≅ F'.obj (X ⊗ Y)) (m₂ : G'.obj X ⊗ Λ.obj Y ≅ G'.obj (X ⊗ Y))
    (h₁ : ((θ.app X).app Y).hom₁ ≫ e₁.hom.app (X ⊗ Y) = e₁.hom.app X ▷ Λ.obj Y ≫ m₁.hom)
    (h₂ : ((θ.app X).app Y).hom₂ ≫ e₂.hom.app (X ⊗ Y) = e₂.hom.app X ▷ Λ.obj Y ≫ m₂.hom) :
    IsIso (tensorTwist e₁ e₂ hα hd θ X Y g.hom) ∧
    (Triangle.mk (α.app X₀) (v X₀) (w X₀)).mor₁ ≫ (G'.map g.hom ≫ m₂.inv) =
        (F'.map g.hom ≫ m₁.inv) ≫
          (((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)).mapTriangle.obj
            (Triangle.mk (α.app X) (v X) (w X))).mor₁ ∧
      (Triangle.mk (α.app X₀) (v X₀) (w X₀)).mor₂ ≫ tensorTwist e₁ e₂ hα hd θ X Y g.hom =
        (G'.map g.hom ≫ m₂.inv) ≫
          (((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)).mapTriangle.obj
            (Triangle.mk (α.app X) (v X) (w X))).mor₂ ∧
      (Triangle.mk (α.app X₀) (v X₀) (w X₀)).mor₃ ≫ (F'.map g.hom ≫ m₁.inv)⟦(1 : ℤ)⟧' =
        tensorTwist e₁ e₂ hα hd θ X Y g.hom ≫
          (((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)).mapTriangle.obj
            (Triangle.mk (α.app X) (v X) (w X))).mor₃ := by
  obtain ⟨hθ, φ, hφ₁, hφ₂, hφ₃⟩ := isIso_tensorTwist_and_exists e₁ e₂ hα hd θ X Y g m₁ m₂ h₁ h₂
  refine ⟨hθ, ?_⟩
  rw [← hφ₁, ← hφ₂, ← hφ₃]
  exact ⟨φ.comm₁, φ.comm₂, φ.comm₃⟩

end Twist

end Langlands.DerivedTensorCone
