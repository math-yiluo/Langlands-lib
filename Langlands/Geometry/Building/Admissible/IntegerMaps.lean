import Langlands.Geometry.Building.Admissible.IntegerAdapted

/-! # Admissible maps of enlarged buildings for an integer-valued valuation -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- KP Definition 14.0.1 for the enlarged buildings of `IntegerValuationBuildingData`. -/
structure IsAdmissibleEnlargedMap (B : IntegerValuationBuildingData v G)
    (B' : IntegerValuationBuildingData v H) (f : G ⟶ H)
    (θ : B.EnlargedBuilding → B'.EnlargedBuilding) : Prop where
  /-- Equivariance for `G(k) → H(k)`. -/
  map_smul : ∀ (g : rationalPoints G) (x : B.EnlargedBuilding),
    θ (g • x) = rationalPoints.map f g • θ x
  /-- Each enlarged apartment maps into one whose torus contains its image,
  with translations given by the induced real cocharacter map. -/
  apartment : ∀ g : rationalPoints G, ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S),
    IsChartTorusMap B B' f g h φ ∧ ∃ a : B.EnlargedApartment → B'.EnlargedApartment,
      (∀ x, θ (B.enlargedTranslatedApartmentMap g x) = B'.enlargedTranslatedApartmentMap h (a x)) ∧
      ∀ (w : V B.S) (x : B.EnlargedApartment),
        a (B.enlargedTranslation w +ᵥ x) =
          B'.enlargedTranslation (cocharacterMapReal φ w) +ᵥ a x

end Langlands.Geometry.Building.IntegerValuationBuildingData
