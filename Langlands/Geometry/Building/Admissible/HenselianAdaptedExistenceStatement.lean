import Langlands.Geometry.Building.Admissible.IntegerAdapted
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData

/-!
# Existence of adapted points over the maximal unramified extension (KP Proposition 14.8.4)

Let `K = F^ur` be the maximal unramified extension of a nonarchimedean local field `F` and
`G ⊆ H` connected reductive `K`-groups. `HenselianAdaptedExistenceStatement` states that pairs
of adapted points for `G` and `H` exist.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

/-- **KP Proposition 14.8.4, existence.** Let `F` be a nonarchimedean local field and
`f : G ⟶ H` a closed immersion of `K`-groups, `K = F^ur`, with building data `B`, `B'` over the
normalized valuation of `K`, and let `aG : A → G` be the split component of `G`. Then some pair
`(x̃, ỹ) ∈ B̃(G) × B̃(H)` is adapted. -/
def HenselianAdaptedExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] (f : G ⟶ H), IsClosedSubgroup f →
    ∀ (B : MaximalUnramified.BuildingData F G) (B' : MaximalUnramified.BuildingData F H)
      (A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (aG : A.toGrp ⟶ G), IsSplitComponent aG →
      ∃ (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding), IsAdaptedPair B B' f aG x y

end Langlands.Geometry.Building
