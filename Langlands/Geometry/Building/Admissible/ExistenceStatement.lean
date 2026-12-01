import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.FullValidity.UnramifiedDescent

/-!
# Existence of admissible embeddings over a local field (KP Corollary 14.7.3)

For a closed immersion `G ⊆ H` of connected reductive groups over a nonarchimedean local field,
there is an admissible embedding `B̃(G) → B̃(H)` of enlarged buildings, for every valid KP
building assignment satisfying unramified descent.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- Existence of admissible embeddings over `F` (KP Proposition 14.7.1, Corollaries 14.7.2 and
14.7.3, with §14.8). Let `𝔅` be a valid KP building assignment whose datum for every connected
reductive group over every nonarchimedean local field satisfies unramified descent
(`KPBuildingDatum.SatisfiesUnramifiedDescent`). For every closed immersion `e : G ⟶ H` of
connected reductive groups over a nonarchimedean local field `F` there is an `e`-admissible map
`B̃(G) → B̃(H)` of the assignment's enlarged buildings. -/
def AdmissibleEmbeddingExistenceStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] (hG : IsConnectedReductive G),
        (𝔅.datum F G hG).SatisfiesUnramifiedDescent) →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
      (e : G ⟶ H), IsClosedSubgroup e →
      ∃ θ : (𝔅.buildingData F G hG).EnlargedBuilding → (𝔅.buildingData F H hH).EnlargedBuilding,
        IsAdmissibleEnlargedMap (𝔅.buildingData F G hG) (𝔅.buildingData F H hH) e θ

end Langlands.Geometry.Building
