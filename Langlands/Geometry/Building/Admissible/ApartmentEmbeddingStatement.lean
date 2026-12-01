import Langlands.Geometry.Building.Admissible.Adapted
import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.GroupScheme.Rational.TorusCentralizer

/-!
# Equivariant embeddings of an apartment into `B(M)` (KP Proposition 14.4.1)

Let `G ⊆ H` be connected reductive groups over a nonarchimedean local field, `A_G` the split
component of `G`, `M = Z_H(A_G)` and `S` the maximal split torus of the building data of `G`.
The `V(S) ⋊ N_G(S)(F)`-equivariant embeddings `A(S, G) → B(M)_S` correspond bijectively, through
their images, to the `V(S)`-orbits in `B(M)_S` fixed by `N_G(S)(F)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Proposition 14.4.1(1), for the maximal split torus `S` of the building data of `G`. Let
`𝔅` be a valid KP building assignment, `e : G ⟶ H` a closed immersion of connected reductive
groups over a nonarchimedean local field `F`, `a_G : A ⟶ G` the split component of `G`,
`m : M ⟶ H` a representative of `Z_H(A_G)` with `M` connected reductive, and `e_M : G ⟶ M`
with `e_M ≫ m = e`. With `B_G`, `B_M` the assignment's building data:

1. (existence) if `y = h · y₀` lies in an apartment `h · A(S')` of `M` whose torus contains `S`
   (through `φ`), and the `V(S)`-orbit of `y` is stable under `N_G(S)(F)`, then there is a
   `V(S) ⋊ N_G(S)(F)`-equivariant embedding `Φ : A(S) → B(M)` whose image contains `y`;
2. (uniqueness) two such embeddings whose images meet are equal.

The image of such an embedding is a single `N_G(S)(F)`-stable `V(S)`-orbit, by its definition
`IsNormalizerApartmentEmbedding`. -/
def NormalizerApartmentEmbeddingStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G H M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] (hG : IsConnectedReductive G)
      (_hH : IsConnectedReductive H) (hM : IsConnectedReductive M) (e : G ⟶ H),
      IsClosedSubgroup e →
      ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (aG : A.toGrp ⟶ G),
        IsSplitComponent aG →
      ∀ (m : M ⟶ H), (torusCentralizer (aG ≫ e)).IsRepresentedBy m →
      ∀ (eM : G ⟶ M), eM ≫ m = e →
        let BG := 𝔅.buildingData F G hG
        let BM := 𝔅.buildingData F M hM
        (∀ (h : rationalPoints M) (φ : BG.S ⟶ BM.S) (y₀ : BM.Apartment),
            IsChartTorusMap BG BM eM 1 h φ →
            (∀ n : normalizerPoints BG.i, ∃ u : V BG.S,
              rationalPoints.map eM (n : rationalPoints G) • BM.translatedApartmentMap h y₀ =
                BM.chartTranslate h φ y₀ u) →
            ∃ Φ : BG.Apartment → BM.ReducedBuilding,
              IsNormalizerApartmentEmbedding BG BM eM Φ ∧
                BM.translatedApartmentMap h y₀ ∈ Set.range Φ) ∧
        ∀ Φ Φ' : BG.Apartment → BM.ReducedBuilding,
          IsNormalizerApartmentEmbedding BG BM eM Φ →
          IsNormalizerApartmentEmbedding BG BM eM Φ' →
          (Set.range Φ ∩ Set.range Φ').Nonempty → Φ = Φ'

end Langlands.Geometry.Building
