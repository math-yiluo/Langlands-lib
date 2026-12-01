import Langlands.Geometry.Building.Admissible.Adapted
import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.GroupScheme.Rational.TorusCentralizer

/-!
# Admissible embeddings from adapted pairs (KP Proposition 14.6.1)

Let `G ⊆ H` be connected reductive groups over a nonarchimedean local field, `A_G` the split
component of `G` and `M = Z_H(A_G)`. For an adapted pair `(x̃, ỹ) ∈ B̃(G) × B̃(H)` there is a
unique admissible embedding `B̃(G) → B̃(H)` taking `x̃` to `ỹ`. On every enlarged apartment
through `x̃` it is the map `x̃ + v ↦ ỹ + v` of the adapted pair, and its reduced component
`B(G) → B(M)` (KP Proposition 14.3.1) restricts on every apartment through the reduced image of
`x̃` to the map `φ_{S, ȳ}` of KP Proposition 14.4.1, `ȳ` the orbit of the image of `ỹ` in `B(M)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Proposition 14.6.1. Let `𝔅` be a valid KP building assignment, `e : G ⟶ H` a closed
immersion of connected reductive groups over a nonarchimedean local field `F`, `a_G : A ⟶ G` the
split component of `G`, `m : M ⟶ H` a representative of `Z_H(A_G)` with `M` connected
reductive, and `e_M : G ⟶ M` with `e_M ≫ m = e`. With `B_G`, `B_M`, `B_H` the assignment's
building data, for every adapted pair `(x̃, ỹ)` (`IsAdaptedPair B_G B_H e a_G x̃ ỹ`):

1. there is a unique `e`-admissible `θ : B̃(G) → B̃(H)` with `θ x̃ = ỹ`;
2. for that `θ`, and every maximal split torus `g S g⁻¹` whose enlarged apartment contains
   `x̃ = g · x₀`:
   * (enlarged form) for every chart `ỹ = h · y₀` of an enlarged apartment of `H` whose torus
     contains `e(g S g⁻¹)` (through `φ`), `θ(x̃ + v) = ỹ + v` for all `v ∈ V(S)`; that is, `θ`
     restricts on `g · Ã(S)` to the map `x̃ + v ↦ ỹ + v` of the adapted pair;
   * (reduced form) if `θ = ψ ∘ (ϕ × e_M*)` with `ϕ : B(G) → B(M)` `e_M`-admissible and
     `ψ : B̃(M) → B̃(H)` `m`-admissible (KP Proposition 14.3.1), and `y_M ∈ B(M)` is the image of
     `ỹ` in `B(M)`, in the form `ψ(y_M, c) = ỹ` for some `c`, then for every chart `x = g · x₀` of
     the reduced image of `x̃`: `ϕ(g · x₀) = y_M`, and the map `ζ_g : z ↦ e_M(g)⁻¹ · ϕ(g · z)` on the
     base apartment `A(S)` is a `V(S) ⋊ N_G(S)(F)`-equivariant embedding `A(S) → B(M)`. So the
     restriction of `ϕ` to the apartment `g · A(S)` of `g S g⁻¹` is the map `φ_{g S g⁻¹, [y_M]}` of
     KP Proposition 14.4.1, and its normalization `ζ_g` is the map `φ_{S, [e_M(g)⁻¹ · y_M]}`, with
     `ζ_g(x₀) = e_M(g)⁻¹ · y_M` (the transport of KP Proposition 14.4.1(2)). -/
def AdaptedEmbeddingStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G H M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] (hG : IsConnectedReductive G)
      (hH : IsConnectedReductive H) (hM : IsConnectedReductive M) (e : G ⟶ H),
      IsClosedSubgroup e →
      ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (aG : A.toGrp ⟶ G),
        IsSplitComponent aG →
      ∀ (m : M ⟶ H), (torusCentralizer (aG ≫ e)).IsRepresentedBy m →
      ∀ (eM : G ⟶ M), eM ≫ m = e →
        let BG := 𝔅.buildingData F G hG
        let BH := 𝔅.buildingData F H hH
        let BM := 𝔅.buildingData F M hM
        ∀ (x : BG.EnlargedBuilding) (y : BH.EnlargedBuilding), IsAdaptedPair BG BH e aG x y →
          (∃! θ : BG.EnlargedBuilding → BH.EnlargedBuilding,
            IsAdmissibleEnlargedMap BG BH e θ ∧ θ x = y) ∧
          ∀ θ : BG.EnlargedBuilding → BH.EnlargedBuilding,
            IsAdmissibleEnlargedMap BG BH e θ → θ x = y →
            (∀ (g : rationalPoints G) (x₀ : BG.EnlargedApartment) (h : rationalPoints H)
                (φ : BG.S ⟶ BH.S) (y₀ : BH.EnlargedApartment),
                BG.enlargedTranslatedApartmentMap g x₀ = x → IsChartTorusMap BG BH e g h φ →
                BH.enlargedTranslatedApartmentMap h y₀ = y →
                ∀ v : V BG.S,
                  θ (BG.enlargedTranslatedApartmentMap g (BG.enlargedTranslation v +ᵥ x₀)) =
                    BH.enlargedChartTranslate h φ y₀ v) ∧
            ∀ (ϕ : BG.ReducedBuilding → BM.ReducedBuilding)
              (ψ : BM.EnlargedBuilding → BH.EnlargedBuilding),
              IsAdmissibleMap BG BM eM ϕ → IsAdmissibleEnlargedMap BM BH m ψ →
              (∀ z : BG.EnlargedBuilding, θ z = ψ (ϕ z.1, centralFactorMap eM z.2)) →
              ∀ (yM : BM.ReducedBuilding) (c : CentralFactor M), ψ (yM, c) = y →
              ∀ (g : rationalPoints G) (x₀ : BG.Apartment), BG.translatedApartmentMap g x₀ = x.1 →
                IsNormalizerApartmentEmbedding BG BM eM
                    (fun z => rationalPoints.map eM g⁻¹ • ϕ (BG.translatedApartmentMap g z)) ∧
                  ϕ (BG.translatedApartmentMap g x₀) = yM

end Langlands.Geometry.Building
