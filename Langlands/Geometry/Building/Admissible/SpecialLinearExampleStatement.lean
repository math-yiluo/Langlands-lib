import Langlands.Geometry.Building.Admissible.Adapted
import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.GroupScheme.SpecialLinearTorus
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-!
# The diagonal torus of `SL₂` (KP Example 14.0.3 and Proposition 14.6.2)

Let `H = SL₂` over a nonarchimedean local field and `T ⊂ H` its diagonal split torus, with the
buildings of a valid KP building assignment. There is no admissible map `B(T) → B(H)` of reduced
buildings, but there are admissible embeddings `B̃(T) → B̃(H)` of enlarged buildings; two adapted
pairs with the same first point and different second points give two different admissible
embeddings, which are not translates of each other by `V(A_H)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Example 14.0.3 and Proposition 14.6.2 for `H = SL₂` and its diagonal split torus
`e : T ⟶ H` (`SpecialLinear.diagonalTorus 0`, with coordinate indexed by the entry other than the
pivot `0 : Fin 2`). Let `𝔅` be a valid KP building assignment and `F` a nonarchimedean local
field, with building data `B_T` and `B_H`. Then:

* (Example 14.0.3) there is no `e`-admissible map `B(T) → B(H)` of reduced buildings;
* (Example 14.0.3) there is an `e`-admissible map `B̃(T) → B̃(H)` of enlarged buildings;
* (Proposition 14.6.2, non-uniqueness) there are a point `x̃ ∈ B̃(T)` and two different points
  `ỹ₁ ≠ ỹ₂` of `B̃(H)` such that `(x̃, ỹ₁)` and `(x̃, ỹ₂)` are adapted pairs (for the split
  component `𝟙 : T ⟶ T` of the split torus `T`), together with `e`-admissible maps `θ₁`, `θ₂`
  with `θᵢ x̃ = ỹᵢ`; and `θ₂` is not a translate `centralTranslate w ∘ θ₁` of `θ₁` by any
  `w ∈ V(A_H)`. -/
def SpecialLinearDiagonalTorusExampleStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F],
      letI : IsAffineHom (splitTorus.commGroupScheme (Spec (CommRingCat.of F))
          (ULift.{u} (SpecialLinear.OffPivot (0 : Fin 2)))).toGrp.X.hom :=
        isAffineHom_splitTorus_spec _ _
      ∀ (hT : IsConnectedReductive (splitTorus.commGroupScheme (Spec (CommRingCat.of F))
          (ULift.{u} (SpecialLinear.OffPivot (0 : Fin 2)))).toGrp)
        (hH : IsConnectedReductive (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F))),
        let e := SpecialLinear.diagonalTorus (0 : Fin 2) (CommRingCat.of F)
        let BT := 𝔅.buildingData F _ hT
        let BH := 𝔅.buildingData F _ hH
        (¬ ∃ Φ : BT.ReducedBuilding → BH.ReducedBuilding, IsAdmissibleMap BT BH e Φ) ∧
        (∃ θ : BT.EnlargedBuilding → BH.EnlargedBuilding, IsAdmissibleEnlargedMap BT BH e θ) ∧
        ∃ (x : BT.EnlargedBuilding) (y₁ y₂ : BH.EnlargedBuilding)
          (θ₁ θ₂ : BT.EnlargedBuilding → BH.EnlargedBuilding),
          y₁ ≠ y₂ ∧ IsAdaptedPair BT BH e (𝟙 _) x y₁ ∧ IsAdaptedPair BT BH e (𝟙 _) x y₂ ∧
          IsAdmissibleEnlargedMap BT BH e θ₁ ∧ θ₁ x = y₁ ∧
          IsAdmissibleEnlargedMap BT BH e θ₂ ∧ θ₂ x = y₂ ∧
          ∀ w : CentralFactor (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)),
            θ₂ ≠ BH.centralTranslate w ∘ θ₁

end Langlands.Geometry.Building
