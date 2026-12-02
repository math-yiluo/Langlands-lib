import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding

/-!
# Fixed points of `Θ` and bounded parts of maximal split tori (KP 12.2.4, 12.3.1)

`ThetaFixedPointTorusStatement` states that, in the setting of KP Theorem 12.7.1 over the
maximal unramified extension `K`, every point of the reduced building of `H` fixed by `Θ` is
fixed by the bounded part of a `G(K)`-conjugate of any given maximal split torus of
`G = (H^Θ)^0`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- **Fixed points of `Θ` lie in fixed apartments (KP 12.2.4, 12.3.1).** Let `F` be a
nonarchimedean local field, `K = F^ur`, `H` a connected reductive `K`-group and `Θ` a finite
group of order prime to the residue characteristic acting on `H` by `θ`. Let `c : C → H`
represent the fixed points `H^Θ` and `j : G → C` be an open immersion from a connected
reductive group `G`. Let `ρ` be an action of `Θ` on the reduced building of `H` by chart
isomorphisms along `θ`, and `i : S → G` a maximal split torus. Then for every point `y` fixed
by every `ρ(t)` there is `g ∈ G(K)` such that `g s g⁻¹` fixes `y` for every `s` in the bounded
part `S(K)^1` (`characterValuationKernel`), the group `G(K)` acting through `j ≫ c`. -/
def ThetaFixedPointTorusStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom],
    IsConnectedReductive H →
    ∀ (Θ : Type u) [Group Θ] [Finite Θ], ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (C : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (c : C ⟶ H), IsFixedPointRepresentation θ c →
    ∀ (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
      (j : G ⟶ C), IsOpenImmersion j.hom.hom.left → IsConnectedReductive G →
    ∀ (BH : MaximalUnramified.BuildingData F H) (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      MaximalUnramified.IsThetaBuildingAction F θ BH ρ →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (i : S.toGrp ⟶ G), IsMaximalSplitTorus i →
    ∀ y : BH.ReducedBuilding, (∀ t : Θ, ρ t y = y) →
      ∃ g : rationalPoints G,
        ∀ s ∈ characterValuationKernel (MaximalUnramified.valuation F) S.toGrp,
          rationalPoints.map (j ≫ c) (g * rationalPoints.map i s * g⁻¹) • y = y

end Langlands.Geometry.Building
