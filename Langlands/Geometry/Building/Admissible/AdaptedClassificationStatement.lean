import Langlands.Geometry.Building.Admissible.Adapted
import Langlands.Geometry.Building.FullValidity.Assignment

/-!
# Comparison of admissible embeddings through adapted pairs (KP Proposition 14.6.2)

Let `G ⊆ H` be connected reductive groups over a nonarchimedean local field and `A_G` the split
component of `G`. Two admissible embeddings determined by adapted pairs `(x̃₁, ỹ₁)` and
`(x̃₂, ỹ₂)` agree exactly when `ỹ₂ - ỹ₁ = x̃₂ - x̃₁` in `V(S)` for a maximal split torus `S` whose
apartment contains `x̃₁` and `x̃₂`; and every admissible embedding `θ` gives adapted pairs
`(x̃, θ x̃)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Proposition 14.6.2. Let `𝔅` be a valid KP building assignment, `e : G ⟶ H` a closed
immersion of connected reductive groups over a nonarchimedean local field `F` and
`a_G : A ⟶ G` the split component of `G`, with building data `B_G`, `B_H`.

1. Let `(x̃₁, ỹ₁)` and `(x̃₂, ỹ₂)` be adapted pairs and `θ₁`, `θ₂` `e`-admissible maps with
   `θᵢ x̃ᵢ = ỹᵢ`. For every chart in which `x̃₁ = g · x₀` and `x̃₂ = g · (v + x₀)` with
   `v ∈ V(S)`, and every chart `ỹ₁ = h · y₀` of an apartment of `H` whose torus contains
   `e(g S g⁻¹)` (through `φ`), `θ₁ = θ₂` if and only if `ỹ₂ = ỹ₁ + v`
   (`enlargedChartTranslate`).
2. If `θ : B̃(G) → B̃(H)` is `e`-admissible, then `(x̃, θ x̃)` is an adapted pair for every
   `x̃ ∈ B̃(G)`. -/
def AdaptedEmbeddingComparisonStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
      (e : G ⟶ H), IsClosedSubgroup e →
      ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (aG : A.toGrp ⟶ G),
        IsSplitComponent aG →
        let BG := 𝔅.buildingData F G hG
        let BH := 𝔅.buildingData F H hH
        (∀ (x₁ x₂ : BG.EnlargedBuilding) (y₁ y₂ : BH.EnlargedBuilding)
            (θ₁ θ₂ : BG.EnlargedBuilding → BH.EnlargedBuilding),
            IsAdaptedPair BG BH e aG x₁ y₁ → IsAdaptedPair BG BH e aG x₂ y₂ →
            IsAdmissibleEnlargedMap BG BH e θ₁ → θ₁ x₁ = y₁ →
            IsAdmissibleEnlargedMap BG BH e θ₂ → θ₂ x₂ = y₂ →
            ∀ (g : rationalPoints G) (x₀ : BG.EnlargedApartment) (v : V BG.S)
              (h : rationalPoints H) (φ : BG.S ⟶ BH.S) (y₀ : BH.EnlargedApartment),
              BG.enlargedTranslatedApartmentMap g x₀ = x₁ →
              BG.enlargedTranslatedApartmentMap g (BG.enlargedTranslation v +ᵥ x₀) = x₂ →
              IsChartTorusMap BG BH e g h φ → BH.enlargedTranslatedApartmentMap h y₀ = y₁ →
              (θ₁ = θ₂ ↔ y₂ = BH.enlargedChartTranslate h φ y₀ v)) ∧
        ∀ θ : BG.EnlargedBuilding → BH.EnlargedBuilding, IsAdmissibleEnlargedMap BG BH e θ →
          ∀ x : BG.EnlargedBuilding, IsAdaptedPair BG BH e aG x (θ x)

end Langlands.Geometry.Building
