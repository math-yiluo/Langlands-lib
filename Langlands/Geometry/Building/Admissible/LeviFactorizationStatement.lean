import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.GroupScheme.Rational.TorusCentralizer

/-!
# Factorization of admissible embeddings through `M = Z_H(A_G)` (KP Proposition 14.3.1)

Let `G ⊆ H` be connected reductive groups over a nonarchimedean local field, `A_G` the split
component of `G` and `M = Z_H(A_G)`. For admissible embeddings `ϕ : B(G) → B(M)` and
`ψ : B̃(M) → B̃(H)`, the composite of `ϕ × e_*` with `ψ` is an admissible embedding
`B̃(G) → B̃(H)`, where `e_* : V(A_G) → V(A_M)` is induced by the inclusion `G ⊆ M`; every admissible embedding `B̃(G) → B̃(H)` arises in
this way from a unique pair `(ϕ, ψ)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Proposition 14.3.1. Let `𝔅` be a valid KP building assignment, `e : G ⟶ H` a closed
immersion of connected reductive groups over a nonarchimedean local field `F`, `a_G : A ⟶ G` the
split component of `G`, `m : M ⟶ H` a representative of the centralizer `Z_H(A_G)` with `M`
connected reductive, and `e_M : G ⟶ M` with `e_M ≫ m = e`. With `B_G`, `B_M`, `B_H` the
assignment's building data:

1. for every `e_M`-admissible `ϕ : B(G) → B(M)` and `m`-admissible `ψ : B̃(M) → B̃(H)`, the map
   `(x, c) ↦ ψ(ϕ x, e_M* c)` is an `e`-admissible map `B̃(G) → B̃(H)`, where
   `e_M* = centralFactorMap e_M : V(A_G) → V(A_M)`;
2. every `e`-admissible `θ : B̃(G) → B̃(H)` is of this form for a unique such pair `(ϕ, ψ)`. -/
def AdmissibleLeviFactorizationStatement : Prop :=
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
        (∀ (ϕ : BG.ReducedBuilding → BM.ReducedBuilding)
            (ψ : BM.EnlargedBuilding → BH.EnlargedBuilding),
            IsAdmissibleMap BG BM eM ϕ → IsAdmissibleEnlargedMap BM BH m ψ →
              IsAdmissibleEnlargedMap BG BH e
                (fun z => ψ (ϕ z.1, centralFactorMap eM z.2))) ∧
        ∀ θ : BG.EnlargedBuilding → BH.EnlargedBuilding, IsAdmissibleEnlargedMap BG BH e θ →
          ∃! p : (BG.ReducedBuilding → BM.ReducedBuilding) ×
              (BM.EnlargedBuilding → BH.EnlargedBuilding),
            IsAdmissibleMap BG BM eM p.1 ∧ IsAdmissibleEnlargedMap BM BH m p.2 ∧
              ∀ z : BG.EnlargedBuilding, θ z = p.2 (p.1 z.1, centralFactorMap eM z.2)

end Langlands.Geometry.Building
