import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.FullValidity.Assignment

/-!
# Admissible maps for isomorphisms (KP Lemma 14.0.5)

For an isomorphism `f : G ⟶ H` of connected reductive groups over a nonarchimedean local field
and a valid KP building assignment `𝔅`, there is a unique `f`-admissible map `B(G) → B(H)` of
reduced buildings, which is bijective. Its product with the map `V(A_G) → V(A_H)` induced by `f`
is an `f`-admissible map `B̃(G) → B̃(H)` of enlarged buildings, and every `f`-admissible map of
enlarged buildings is a translate of it by `V(A_H)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Lemma 14.0.5. Let `𝔅` be a valid KP building assignment and `f : G ⟶ H` an isomorphism
of connected reductive groups over a nonarchimedean local field `F`, with building data
`B = 𝔅.buildingData F G hG` and `B' = 𝔅.buildingData F H hH`. There is an `f`-admissible map
`Φ : B(G) → B(H)` such that

* every `f`-admissible map `B(G) → B(H)` equals `Φ`, and `Φ` is bijective;
* `(x, c) ↦ (Φ x, f_* c)` is an `f`-admissible map `B̃(G) → B̃(H)`, where
  `f_* = centralFactorMap f : V(A_G) → V(A_H)`;
* every `f`-admissible map `Φ' : B̃(G) → B̃(H)` is `z ↦ (Φ z.1, f_* z.2) + w` for some
  `w ∈ V(A_H)` (`centralTranslate`). -/
def AdmissibleIsomorphismStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
      (f : G ⟶ H), IsIso f →
      let B := 𝔅.buildingData F G hG
      let B' := 𝔅.buildingData F H hH
      ∃ Φ : B.ReducedBuilding → B'.ReducedBuilding,
        IsAdmissibleMap B B' f Φ ∧
        (∀ Ψ : B.ReducedBuilding → B'.ReducedBuilding, IsAdmissibleMap B B' f Ψ → Ψ = Φ) ∧
        Function.Bijective Φ ∧
        IsAdmissibleEnlargedMap B B' f (fun z => (Φ z.1, centralFactorMap f z.2)) ∧
        ∀ Φ' : B.EnlargedBuilding → B'.EnlargedBuilding, IsAdmissibleEnlargedMap B B' f Φ' →
          ∃ w : CentralFactor H, ∀ z : B.EnlargedBuilding,
            Φ' z = B'.centralTranslate w (Φ z.1, centralFactorMap f z.2)

end Langlands.Geometry.Building
