import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding

/-!
# Existence of the fixed-point map (KP Theorem 12.7.1(1))

`FiniteGroupBuildingExistenceStatement` is the existence part of KP Theorem 12.7.1(1) over the
maximal unramified extension `K` of a nonarchimedean local field, in the reduced form of
KP 12.3.2: for `G = (H^Θ)^0` with every split central torus of `G` central in `H`, there is an
injective `G(K)`-equivariant map `B(G) → B(H)` onto `B(H)^Θ` that is affine on apartments
(`MaximalUnramified.IsFixedPointEmbedding`). It has exactly the hypotheses of
`FiniteGroupBuildingStatement`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- **Existence of the fixed-point map (KP Theorem 12.7.1(1), over `K`).** Let `F` be a
nonarchimedean local field, `K = F^ur`, `H` a connected reductive group over `K`, and `Θ` a
finite group of order prime to the residue characteristic acting on `H` by `θ`. Let
`c : C → H` represent the fixed points `H^Θ`, `j : G → C` an open immersion from a connected
reductive group `G`, and assume that every split central torus of `G` is central in `H`
(KP 12.3.2). For all building data of `H` and `G` over `K` and every action `ρ` of `Θ` on
`B(H)` by chart isomorphisms along `θ`, there is a map `ι : B(G) → B(H)` that is injective,
`G(K)`-equivariant, onto `B(H)^Θ` and affine on apartments as in
`MaximalUnramified.HasFixedPointApartmentComparison`. -/
def FiniteGroupBuildingExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom],
    IsConnectedReductive H →
    ∀ (Θ : Type u) [Group Θ] [Finite Θ], ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (C : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (c : C ⟶ H), IsFixedPointRepresentation θ c →
    ∀ (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
      (j : G ⟶ C), IsOpenImmersion j.hom.hom.left → IsConnectedReductive G →
      IsCentralSplitToriCentral (j ≫ c) →
    ∀ (BH : MaximalUnramified.BuildingData F H) (BG : MaximalUnramified.BuildingData F G)
      (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      MaximalUnramified.IsThetaBuildingAction F θ BH ρ →
      ∃ emb : BG.ReducedBuilding → BH.ReducedBuilding,
        MaximalUnramified.IsFixedPointEmbedding BG BH (j ≫ c) ρ emb

end Langlands.Geometry.Building
