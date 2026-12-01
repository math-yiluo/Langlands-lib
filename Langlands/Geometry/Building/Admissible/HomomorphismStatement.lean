import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.Admissible.LiftCondition
import Langlands.Geometry.Building.FullValidity.UnramifiedDescent

/-!
# Admissible maps for homomorphisms satisfying the lift condition (KP Chapter 14)

For a homomorphism `f : G ⟶ H` of connected reductive groups over a nonarchimedean local field
satisfying the lift condition of KP p.492, there is an `f`-admissible map `B̃(G) → B̃(H)` of
enlarged buildings, for every valid KP building assignment satisfying unramified descent.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- Existence of admissible maps for homomorphisms (KP Chapter 14: the factorization
`G → f(G) → H` of p.492, Proposition 14.1.1 for the quotient map, the existence of admissible
embeddings for the closed immersion and Fact 14.0.2). Let `𝔅` be a valid KP building assignment
whose datum for every connected reductive group over every nonarchimedean local field satisfies
unramified descent. For every homomorphism `f : G ⟶ H` of connected reductive groups over a
nonarchimedean local field `F` satisfying `SatisfiesLiftCondition f` there is an
`f`-admissible map `B̃(G) → B̃(H)` of the assignment's enlarged buildings. -/
def AdmissibleHomomorphismStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] (hG : IsConnectedReductive G),
        (𝔅.datum F G hG).SatisfiesUnramifiedDescent) →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
      (f : G ⟶ H), SatisfiesLiftCondition f →
      ∃ Φ : (𝔅.buildingData F G hG).EnlargedBuilding → (𝔅.buildingData F H hH).EnlargedBuilding,
        IsAdmissibleEnlargedMap (𝔅.buildingData F G hG) (𝔅.buildingData F H hH) f Φ

end Langlands.Geometry.Building
