import Langlands.Geometry.Building.Admissible.IntegerMaps
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData

/-! # Admissible embeddings through adapted pairs over the maximal unramified field -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

/-- The enlarged-building correspondence of KP Propositions 14.6.1 and 14.6.2(2)
over `K = F^ur`. Every admissible map for a closed immersion is injective and
its graph consists of adapted pairs. Each adapted pair lies on the graph of
exactly one admissible map. -/
def UnramifiedAdaptedEmbeddingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (f : G ⟶ H), IsClosedSubgroup f →
    ∀ (B : MaximalUnramified.BuildingData F G) (B' : MaximalUnramified.BuildingData F H)
      (A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (aG : A.toGrp ⟶ G), IsSplitComponent aG →
    (∀ θ : B.EnlargedBuilding → B'.EnlargedBuilding, IsAdmissibleEnlargedMap B B' f θ →
      Function.Injective θ ∧ ∀ x, IsAdaptedPair B B' f aG x (θ x)) ∧
    ∀ (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding), IsAdaptedPair B B' f aG x y →
      ∃! θ : B.EnlargedBuilding → B'.EnlargedBuilding,
        IsAdmissibleEnlargedMap B B' f θ ∧ θ x = y

end Langlands.Geometry.Building
