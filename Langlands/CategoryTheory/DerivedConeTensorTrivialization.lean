import Langlands.CategoryTheory.DerivedConeTensorTriangle
import Langlands.Tactic.KernelCongr

/-!
# Twists of derived cone triangles by trivialized objects

Let `T = DerivedCone.derivedConeTriangle τ` be the functor of derived cone triangles of a natural
transformation `τ`, identified through `e₁`, `e₂` with functors `F'`, `G'` and distinguished
triangles `F' X ⟶ G' X ⟶ Z X ⟶ F' X[1]` (hypothesis `hd`), and let
`θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ` be a tensor comparison with components
`T(X) ⊗ Λ(Y) ⟶ T(X ⊗ Y)`. If `θ` satisfies the unit law at `X` with an isomorphism
`υ : Λ(𝟙) ⟶ 𝟙`, then for `g : X₀ ⟶ X ⊗ Y` and an isomorphism `t : Y ≅ 𝟙` the map of third
vertices transported along `g ≫ (X ◁ t) ≫ ρ_X` is the twist `tensorTwist … g` followed by
`Z X ◁ (Λ t ≫ υ)` and the right unitor (`transportMap_comp_rightUnitor`).

The proof uses a general fact on functorial cones (`transportMap_comp_eq_twist_comp_app`):
transported maps of composites with an isomorphism `m` factor through the transported map of a
morphism `φ` whose composite with `H(m)` is a component of a natural transformation to the
identity.
-/

noncomputable section

universe w v u w' v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

section RightUnitor

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]

/-- For `m : L ⟶ 𝟙`, the natural transformation `- ⊗ L ⟶ 𝟭` with components `(A ◁ m) ≫ ρ_A`. -/
@[simps]
def whiskerRightUnitorTrans {L : 𝒞} (m : L ⟶ 𝟙_ 𝒞) : (curriedTensor 𝒞).flip.obj L ⟶ 𝟭 𝒞 where
  app A := (A ◁ m) ≫ (ρ_ A).hom
  naturality A B f := by
    change (f ▷ L) ≫ (B ◁ m) ≫ (ρ_ B).hom = ((A ◁ m) ≫ (ρ_ A).hom) ≫ f
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

omit [MonoidalCategory 𝒞] in
/-- A square `s ≫ d = a ≫ b` followed by `d ≫ c = k`. -/
theorem comp_comp_eq_of_square {P Q R S P' : 𝒞} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S}
    {s : P ⟶ P'} {d : P' ⟶ R} {k : P' ⟶ S} (h₁ : s ≫ d = a ≫ b) (h₂ : d ≫ c = k) :
    a ≫ b ≫ c = s ≫ k := by
  rw [← reassoc_of% h₁, h₂]

end RightUnitor

section Transport

open Langlands.CategoryTheory

variable {𝒳 : Type*} [Category* 𝒳] {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟]
  [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟]
  {P R : 𝒳 ⥤ 𝒟} {β : P ⟶ R} (H : FunctorialCone β)
  {V : 𝒳 → 𝒟} {v : ∀ X, R.obj X ⟶ V X} {w : ∀ X, V X ⟶ (P.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (β.app X) (v X) (w X) ∈ distTriang 𝒟)

/-- Let `φ : E(H X) ⟶ H X'` and an isomorphism `m : X' ⟶ X` be such that `φ ≫ H(m)` is the
component at `H X` of a natural transformation `η : E ⟶ 𝟭` that is invertible at `V X`. Then for
`g : X₀ ⟶ X'` the transported map of `g ≫ m` is the transported map of `g`, followed by the
inverse (`invOrZero`) of the transported `φ` and by `η` at `V X`. -/
theorem transportMap_comp_eq_twist_comp_app (E : 𝒟 ⥤ 𝒟) {X₀ X X' : 𝒳}
    (φ : E.obj (H.functor.obj X) ⟶ H.functor.obj X') (g : X₀ ⟶ X') (m : X' ⟶ X) [IsIso m]
    (η : E ⟶ 𝟭 𝒟) [IsIso (η.app (V X))] (h : φ ≫ H.functor.map m = η.app (H.functor.obj X)) :
    H.transportMap hd (g ≫ m) =
      (H.transportMap hd g ≫ invOrZero (H.transportHom hd H hd E φ)) ≫ η.app (V X) := by
  have key : H.transportHom hd H hd E φ ≫ H.transportMap hd m = η.app (V X) := by
    rw [FunctorialCone.transportHom_comp_transportMap]
    exact H.transportHom_eq_app hd η _ h
  have : IsIso (H.transportMap hd m) := FunctorialCone.isIso_transportMap_of_isIso hd H m
  have : IsIso (H.transportHom hd H hd E φ) := by
    have : IsIso (H.transportHom hd H hd E φ ≫ H.transportMap hd m) := by
      rw [key]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (H.transportMap hd m)
  rw [invOrZero_eq, ← key, Category.assoc, IsIso.inv_hom_id_assoc,
    FunctorialCone.transportMap_comp]

end Transport

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]

local instance hasColimitsOfSize_derivedConeTensorTrivialization_C : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_derivedConeTensorTrivialization_D : HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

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

/-- The third component of `θ` at `(X, Y)` followed by the map of derived cone triangles of
`(X ◁ t) ≫ ρ_X`, for `t : Y ⟶ 𝟙`, is `(T(X)₃ ◁ (Λ t ≫ υ)) ≫ ρ` when the third component of `θ` at
`(X, 𝟙)` satisfies the unit law with `υ : Λ(𝟙) ⟶ 𝟙`. -/
theorem tensorTriangleApp_hom₃_comp_rightUnitor (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    (X Y : DerivedCategory C) (t : Y ⟶ 𝟙_ _) (υ : Λ.obj (𝟙_ _) ⟶ 𝟙_ _)
    (hunit : ((θ.app X).app (𝟙_ _)).hom₃ ≫
        ((DerivedCone.derivedConeTriangle τ).map (ρ_ X).hom).hom₃ =
      (((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ◁ υ) ≫ (ρ_ _).hom) :
    (tensorTriangleApp θ X Y).hom₃ ≫
        ((DerivedCone.derivedConeTriangle τ).map ((X ◁ t) ≫ (ρ_ X).hom)).hom₃ =
      (((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ◁ (Λ.map t ≫ υ)) ≫ (ρ_ _).hom := by
  have nat := congrArg Pretriangulated.TriangleMorphism.hom₃ ((θ.app X).naturality t)
  rw [Pretriangulated.comp_hom₃, Pretriangulated.comp_hom₃] at nat
  rw [Functor.map_comp, Pretriangulated.comp_hom₃, whiskerLeft_comp_assoc]
  kexact comp_comp_eq_of_square nat hunit

/-- **Twists followed by trivializations.** Let `θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ`
satisfy the unit law at `X` with an isomorphism `υ : Λ(𝟙) ⟶ 𝟙` (the invertibility of `υ` is the
last hypothesis). For `g : X₀ ⟶ X ⊗ Y` and an
isomorphism `t : Y ≅ 𝟙`, the transported map of `g ≫ (X ◁ t) ≫ ρ_X` is `tensorTwist` at `g`
followed by `Z X ◁ (Λ t ≫ υ)` and the right unitor. -/
theorem transportMap_comp_rightUnitor (θ : sourceBifunctor τ Λ ⟶ targetBifunctor τ)
    {X₀ : DerivedCategory C} (X Y : DerivedCategory C) (g : X₀ ⟶ X ⊗ Y) (t : Y ≅ 𝟙_ _)
    (υ : Λ.obj (𝟙_ _) ⟶ 𝟙_ _)
    (hunit : ((θ.app X).app (𝟙_ _)).hom₃ ≫
        ((DerivedCone.derivedConeTriangle τ).map (ρ_ X).hom).hom₃ =
      (((DerivedCone.derivedConeTriangle τ).obj X).obj₃ ◁ υ) ≫ (ρ_ _).hom) (hυ : IsIso υ) :
    (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor (DerivedCone.derivedConeTriangle τ)
        e₁ e₂ hα (DerivedCone.derivedConeTriangle_distinguished τ)).transportMap hd
        (g ≫ (X ◁ t.hom) ≫ (ρ_ X).hom) =
      tensorTwist e₁ e₂ hα hd θ X Y g ≫ (Z X ◁ (Λ.map t.hom ≫ υ)) ≫ (ρ_ (Z X)).hom := by
  have := hυ
  have : IsIso ((whiskerRightUnitorTrans (Λ.map t.hom ≫ υ)).app (Z X)) := by
    rw [whiskerRightUnitorTrans_app]
    infer_instance
  exact transportMap_comp_eq_twist_comp_app
    (Langlands.CategoryTheory.FunctorialCone.ofTriangleFunctor (DerivedCone.derivedConeTriangle τ)
      e₁ e₂ hα (DerivedCone.derivedConeTriangle_distinguished τ)) hd
    ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj Y)) (X := X) (X' := X ⊗ Y)
    (tensorTriangleApp θ X Y).hom₃ g ((X ◁ t.hom) ≫ (ρ_ X).hom)
    (whiskerRightUnitorTrans (Λ.map t.hom ≫ υ))
    (tensorTriangleApp_hom₃_comp_rightUnitor θ X Y t.hom υ hunit)

end Langlands.DerivedTensorCone
