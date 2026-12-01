import Langlands.Geometry.Building.Admissible.Maps

/-!
# Central translates of admissible maps (KP Definition 14.0.1)

If `Φ : B̃(G) → B̃(H)` is `f`-admissible, then so is its translate `z ↦ Φ(z) + w` by any
`w ∈ V(A_H)`, for every homomorphism `f`. In KP Lemma 14.0.5 (isomorphisms) and Proposition
14.1.1 (quotient maps satisfying the lift condition of KP p.492) every admissible map of enlarged
buildings is such a translate of one of them. The statement is made for arbitrary supplied
building data.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- Translates of admissible maps of enlarged buildings by `V(A_H)`: for every homomorphism
`f`, if `Φ : B̃(G) → B̃(H)` is `f`-admissible, so is `z ↦ Φ(z) + w` for every `w ∈ V(A_H)`
(from KP Definition 14.0.1; in KP Lemma 14.0.5, for isomorphisms, and Proposition 14.1.1, for
quotient maps satisfying the lift condition of KP p.492, all admissible maps arise this way from
one). The statement is made for arbitrary supplied building data. -/
def AdmissibleCentralTranslateStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (B : ValuationBuildingData G) (B' : ValuationBuildingData H) (f : G ⟶ H)
    (Φ : B.EnlargedBuilding → B'.EnlargedBuilding), IsAdmissibleEnlargedMap B B' f Φ →
      ∀ w : CentralFactor H, IsAdmissibleEnlargedMap B B' f (B'.centralTranslate w ∘ Φ)

end Langlands.Geometry.Building
