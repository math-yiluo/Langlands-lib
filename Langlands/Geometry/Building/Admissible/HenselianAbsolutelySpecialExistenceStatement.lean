import Langlands.Geometry.Building.Admissible.IntegerAdapted
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence
import Langlands.Geometry.Building.QuasiSplitScalarExtensionFamily

/-!
# Existence of adapted pairs with an absolutely special source point (KP Proposition 14.8.4)

Let `K = F^ur` be the maximal unramified extension of a nonarchimedean local field `F` and
`G ⊆ H` connected reductive `K`-groups. `HenselianAbsolutelySpecialExistenceStatement` states
that some pair of adapted points for `G` and `H` has an absolutely special first point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

/-- **KP Proposition 14.8.4, existence with an absolutely special point.** Let `F` be a
nonarchimedean local field and `f : G ⟶ H` a closed immersion of `K`-groups, `K = F^ur`, with
building data `B`, `B'` over the normalized valuation of `K`, let `aG : A → G` be the split
component of `G`, and let `Z` be a torus representing the centralizer of the maximal split
torus of `B`. Then some pair `(x̃, ỹ) ∈ B̃(G) × B̃(H)` is adapted and `x̃` is absolutely special
for the scalar extensions `quasiSplitScalarExtensions` of `B(G)` built from `Z` (`G` is
quasi-split over `K`). -/
def HenselianAbsolutelySpecialExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] (f : G ⟶ H), IsClosedSubgroup f →
    ∀ (B : MaximalUnramified.BuildingData F G) (B' : MaximalUnramified.BuildingData F H)
      (A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (aG : A.toGrp ⟶ G), IsSplitComponent aG →
    ∀ (Z : TorusCentralizerTorusData B.i),
      ∃ (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding),
        IsAbsolutelySpecialEnlarged
            (quasiSplitScalarExtensions (MaximalUnramified.valuation_surjective F)
              (MaximalUnramified.valuationSubring_isHenselian F) Z
              (MaximalUnramified.isQuasiSplit F B.isConnectedReductive)) x ∧
          IsAdaptedPair B B' f aG x y

end Langlands.Geometry.Building
