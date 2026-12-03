import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding

/-!
# Gluing a fixed apartment chart into a fixed-point map

`MaximalUnramified.IsFixedApartmentChart` collects the properties of one affine chart
`x ↦ h · a(x)` from the apartment of `G` into the reduced building of `H` that make it
descend to a fixed-point map of KP Theorem 12.7.1(1). `FixedApartmentChartGluingStatement`
states that such a chart yields a map with `MaximalUnramified.IsFixedPointEmbedding`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- **A fixed apartment chart.** For `h ∈ H(K)`, a homomorphism `f : S → S_H` of the maximal
split tori and an affine map `a : A(S) → A(S_H)`, the chart `x ↦ h · a(x)` of the reduced
building of `H`:
* is compatible with `φ` on tori up to conjugation by `h` and has linear part induced by `f`
  on the quotients by the central directions, as in `HasFixedPointApartmentComparison`;
* is injective and equivariant along `φ` for the normalizer `N(K)` of `S`;
* sends each vertex `x` of the apartment of `G` to a point fixed by the image of the
  one-stabilizer `G(K)^1 ∩ G(K)_x`;
* lands in the points fixed by every `ρ(t)`, and its `G(K)`-translates cover them. -/
structure IsFixedApartmentChart {Θ : Type u} [Group Θ] (BG : BuildingData F G)
    (BH : BuildingData F H) (φ : G ⟶ H) (ρ : Θ →* Equiv.Perm BH.ReducedBuilding)
    (h : rationalPoints H) (f : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment) : Prop where
  /-- `h f(s) h⁻¹ = φ(s)` on the maximal split torus of `G`. -/
  torus_comp : CommGroupScheme.groupHom f ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ φ
  /-- The linear part of `a` is induced by `f` on real cocharacters modulo central
  directions. -/
  linear_comp : a.linear.comp (rootAnnihilator BG.i).mkQ =
    (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f)
  /-- `a` is injective. -/
  injective : Function.Injective a
  /-- The chart is equivariant along `φ` for the normalizer of the maximal split torus. -/
  normalizer_smul : ∀ (n : normalizerPoints BG.i) (x : BG.Apartment),
    BH.translatedApartmentMap h (a (n • x)) =
      rationalPoints.map φ (n : rationalPoints G) • BH.translatedApartmentMap h (a x)
  /-- The image of the one-stabilizer of a vertex fixes the chart image of the vertex. -/
  vertex_fixed : ∀ x : BG.Apartment, AffineRootSystem.IsVertex BG.affineRoots x →
    ∀ g ∈ BG.oneStabilizer (BG.apartmentMap x),
      rationalPoints.map φ g • BH.translatedApartmentMap h (a x) =
        BH.translatedApartmentMap h (a x)
  /-- The chart lies in the fixed points of `ρ`. -/
  mem_fixed : ∀ (x : BG.Apartment) (t : Θ),
    ρ t (BH.translatedApartmentMap h (a x)) = BH.translatedApartmentMap h (a x)
  /-- The `G(K)`-translates of the chart cover the fixed points of `ρ`. -/
  fixed_covered : ∀ y : BH.ReducedBuilding, (∀ t : Θ, ρ t y = y) →
    ∃ (g : rationalPoints G) (x : BG.Apartment),
      rationalPoints.map φ g • BH.translatedApartmentMap h (a x) = y

end MaximalUnramified

/-- **Gluing a fixed apartment chart.** Let `F` be a nonarchimedean local field, `K = F^ur`,
`Θ` a group acting on a `K`-group `H` by `θ` and on the reduced building of `H` by chart
isomorphisms along `θ`, `c : C → H` a representation of the fixed points `H^Θ` and
`j : G → C` a homomorphism of `K`-groups. For all building data of `G` and `H`, every fixed
apartment chart for `j ≫ c` yields an injective `G(K)`-equivariant map from the reduced
building of `G` onto the `Θ`-fixed points of that of `H`, affine on apartments. -/
def FixedApartmentChartGluingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (Θ : Type u) [Group Θ] (θ : Θ →* Aut H)
    (C : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (c : C ⟶ H),
    IsFixedPointRepresentation θ c →
    ∀ (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
      (j : G ⟶ C) (BH : MaximalUnramified.BuildingData F H)
      (BG : MaximalUnramified.BuildingData F G) (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      MaximalUnramified.IsThetaBuildingAction F θ BH ρ →
      ∀ (h : rationalPoints H) (f : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
        MaximalUnramified.IsFixedApartmentChart BG BH (j ≫ c) ρ h f a →
        ∃ emb : BG.ReducedBuilding → BH.ReducedBuilding,
          MaximalUnramified.IsFixedPointEmbedding BG BH (j ≫ c) ρ emb

end Langlands.Geometry.Building
