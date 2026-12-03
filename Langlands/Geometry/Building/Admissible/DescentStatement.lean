import Langlands.Geometry.Building.Admissible.IntegerMaps
import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.FullValidity.UnramifiedDescent

/-!
# Descent of admissible embeddings from the maximal unramified extension (KP Corollary 14.7.3)

For a valid KP building assignment satisfying unramified descent and a closed immersion `G ⊆ H`
of connected reductive groups over a nonarchimedean local field `F`, admissible embeddings of
enlarged buildings over `F` exist as soon as they exist over `K = F^ur` for the base-changed
groups.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private instance descentStatementAffine {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

/-- **KP Corollary 14.7.3** for the buildings of a KP building assignment. Let `𝔅` be a valid KP
building assignment whose datum for every connected reductive group over every nonarchimedean
local field satisfies unramified descent. Let `e : G ⟶ H` be a closed immersion of connected
reductive groups over a nonarchimedean local field `F`, and `e_K` its base change to
`K = inertiaFixedField F`. If for all building data `C_G`, `C_H` of `G_K`, `H_K` over `K` there
is an `e_K`-admissible map of enlarged buildings, then there is an `e`-admissible map
`B̃(G) → B̃(H)` of the enlarged buildings that `𝔅` assigns. -/
def AdmissibleEmbeddingDescentStatement : Prop :=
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
      (∀ (C_G : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G))
          (C_H : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) H)),
        ∃ θ : C_G.EnlargedBuilding → C_H.EnlargedBuilding,
          IntegerValuationBuildingData.IsAdmissibleEnlargedMap C_G C_H
            ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map e) θ) →
      ∃ θ : (𝔅.buildingData F G hG).EnlargedBuilding → (𝔅.buildingData F H hH).EnlargedBuilding,
        ValuationBuildingData.IsAdmissibleEnlargedMap
          (𝔅.buildingData F G hG) (𝔅.buildingData F H hH) e θ

end Langlands.Geometry.Building
