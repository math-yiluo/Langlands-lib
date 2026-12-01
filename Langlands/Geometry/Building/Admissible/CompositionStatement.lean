import Langlands.Geometry.Building.Admissible.Maps

/-!
# Composites of admissible maps (KP Fact 14.0.2)

If `Φ₁ : B̃(G₁) → B̃(G₂)` is `f₁`-admissible and `Φ₂ : B̃(G₂) → B̃(G₃)` is `f₂`-admissible, then
`Φ₂ ∘ Φ₁` is `f₁ ≫ f₂`-admissible; the same holds for maps of reduced buildings. The statement
is made for arbitrary supplied building data.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Fact 14.0.2. For homomorphisms `f₁ : G₁ ⟶ G₂` and `f₂ : G₂ ⟶ G₃` over a nonarchimedean
local field `F` with building data `B₁, B₂, B₃`, the composite of an `f₁`-admissible map and an
`f₂`-admissible map is `f₁ ≫ f₂`-admissible, both for enlarged and for reduced buildings. -/
def AdmissibleCompositionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G₁.X.hom]
    [IsAffineHom G₂.X.hom] [IsAffineHom G₃.X.hom]
    (B₁ : ValuationBuildingData G₁) (B₂ : ValuationBuildingData G₂)
    (B₃ : ValuationBuildingData G₃) (f₁ : G₁ ⟶ G₂) (f₂ : G₂ ⟶ G₃),
    (∀ (Φ₁ : B₁.EnlargedBuilding → B₂.EnlargedBuilding)
        (Φ₂ : B₂.EnlargedBuilding → B₃.EnlargedBuilding),
        IsAdmissibleEnlargedMap B₁ B₂ f₁ Φ₁ → IsAdmissibleEnlargedMap B₂ B₃ f₂ Φ₂ →
          IsAdmissibleEnlargedMap B₁ B₃ (f₁ ≫ f₂) (Φ₂ ∘ Φ₁)) ∧
    ∀ (Φ₁ : B₁.ReducedBuilding → B₂.ReducedBuilding)
      (Φ₂ : B₂.ReducedBuilding → B₃.ReducedBuilding),
      IsAdmissibleMap B₁ B₂ f₁ Φ₁ → IsAdmissibleMap B₂ B₃ f₂ Φ₂ →
        IsAdmissibleMap B₁ B₃ (f₁ ≫ f₂) (Φ₂ ∘ Φ₁)

end Langlands.Geometry.Building
