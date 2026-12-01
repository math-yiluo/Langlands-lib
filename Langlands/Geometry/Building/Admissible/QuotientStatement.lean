import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.Admissible.LiftCondition
import Langlands.Geometry.Building.FullValidity.Assignment

/-!
# Admissible maps for quotient maps (KP Proposition 14.1.1)

For a quotient map `f : G ⟶ H` of connected reductive groups over a nonarchimedean local field
satisfying the lift condition of KP p.492, and a valid KP building assignment `𝔅`, there is a
unique `f`-admissible map `B(G) → B(H)` of reduced buildings, and it is surjective. Its product
with the map `V(A_G) → V(A_H)` induced by `f` is an `f`-admissible map of enlarged buildings,
and every `f`-admissible map of enlarged buildings is a translate of it by `V(A_H)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Proposition 14.1.1. Let `𝔅` be a valid KP building assignment and `f : G ⟶ H` a quotient
map (faithfully flat homomorphism) of connected reductive groups over a nonarchimedean local
field `F` satisfying the lift condition of KP p.492, with building data
`B = 𝔅.buildingData F G hG` and `B' = 𝔅.buildingData F H hH`. There is an `f`-admissible map
`Φ : B(G) → B(H)` such that

* every `f`-admissible map `B(G) → B(H)` equals `Φ`, and `Φ` is surjective;
* `(x, c) ↦ (Φ x, f_* c)` is an `f`-admissible map `B̃(G) → B̃(H)`, where
  `f_* = centralFactorMap f : V(A_G) → V(A_H)`;
* every `f`-admissible map `Φ' : B̃(G) → B̃(H)` is `z ↦ (Φ z.1, f_* z.2) + w` for some
  `w ∈ V(A_H)` (`centralTranslate`). -/
def AdmissibleQuotientStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
      (f : G ⟶ H), IsQuotientHom f → SatisfiesLiftCondition f →
      let B := 𝔅.buildingData F G hG
      let B' := 𝔅.buildingData F H hH
      ∃ Φ : B.ReducedBuilding → B'.ReducedBuilding,
        IsAdmissibleMap B B' f Φ ∧
        (∀ Ψ : B.ReducedBuilding → B'.ReducedBuilding, IsAdmissibleMap B B' f Ψ → Ψ = Φ) ∧
        Function.Surjective Φ ∧
        IsAdmissibleEnlargedMap B B' f (fun z => (Φ z.1, centralFactorMap f z.2)) ∧
        ∀ Φ' : B.EnlargedBuilding → B'.EnlargedBuilding, IsAdmissibleEnlargedMap B B' f Φ' →
          ∃ w : CentralFactor H, ∀ z : B.EnlargedBuilding,
            Φ' z = B'.centralTranslate w (Φ z.1, centralFactorMap f z.2)

end Langlands.Geometry.Building
