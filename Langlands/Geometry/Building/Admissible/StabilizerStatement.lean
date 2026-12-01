import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.FullValidity.Assignment

/-!
# Stabilizers and parahoric subgroups under admissible embeddings

For an admissible embedding `θ : B̃(G) → B̃(H)` of enlarged buildings for a closed immersion
`G ⊆ H` of connected reductive groups over a nonarchimedean local field, the full stabilizer
`G(F)_z` of every point `z ∈ B̃(G)` maps into `H(F)_{θ(z)}`, and the parahoric subgroup
`G(F)^0_z` maps into `H(F)^0_{θ(z)}`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- Stabilizers under admissible embeddings. Let `𝔅` be a valid KP building assignment and
`e : G ⟶ H` a closed immersion of connected reductive groups over a nonarchimedean local field
`F`, with building data `B_G = 𝔅.buildingData F G hG`, `B_H = 𝔅.buildingData F H hH` and
parahoric data `P_G = (𝔅.datum F G hG).base`, `P_H = (𝔅.datum F H hH).base`. For every
`e`-admissible `θ : B̃(G) → B̃(H)` and every `z ∈ B̃(G)`:

1. `e(G(F)_z) ⊆ H(F)_{θ z}` for the full stabilizers of points of the enlarged buildings
   (`enlargedStabilizer`);
2. `e(Q_G) ⊆ Q_H` whenever `Q_G` is the parahoric subgroup of `P_G` at the reduced image of `z`
   and `Q_H` that of `P_H` at the reduced image of `θ z` (`ParahoricBuildingData.IsParahoricAt`).
-/
def AdmissibleEmbeddingStabilizerStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
      (e : G ⟶ H), IsClosedSubgroup e →
      let BG := 𝔅.buildingData F G hG
      let BH := 𝔅.buildingData F H hH
      ∀ θ : BG.EnlargedBuilding → BH.EnlargedBuilding, IsAdmissibleEnlargedMap BG BH e θ →
        ∀ z : BG.EnlargedBuilding,
          BG.enlargedStabilizer z ≤
              (BH.enlargedStabilizer (θ z)).comap (rationalPoints.map e) ∧
          ∀ (QG : Subgroup (rationalPoints G)) (QH : Subgroup (rationalPoints H)),
            (𝔅.datum F G hG).base.IsParahoricAt z.1 QG →
            (𝔅.datum F H hH).base.IsParahoricAt (θ z).1 QH →
              QG ≤ QH.comap (rationalPoints.map e)

end Langlands.Geometry.Building
