import Langlands.Geometry.Building.Admissible.IntegerEnlarged

/-!
# Adapted pairs for an integer-valued valuation (KP Definition 14.5.1 and Remark 14.5.2)

The notions of `Langlands.Geometry.Building.Admissible.Adapted`, for building data
`IntegerValuationBuildingData v G` over a field with an integer-valued valuation, such as the
maximal unramified extension of a nonarchimedean local field (KP §14.8 works over a strictly
Henselian field).

* `IntegerValuationBuildingData.IsChartTorusMap B B' f g h φ`: `f` maps the maximal split torus
  `g S g⁻¹` into `h S' h⁻¹` through `φ`.
* `enlargedTorusLocus`, `enlargedChartTranslate`, `IsAdaptedChart`, `IsAdaptedPair`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- `f` maps the maximal split torus `g S g⁻¹` of `G` into the maximal split torus `h S' h⁻¹`
of `H`, through `φ : S → S'`. -/
def IsChartTorusMap (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)
    (f : G ⟶ H) (g : rationalPoints G) (h : rationalPoints H) (φ : B.S ⟶ B'.S) : Prop :=
  B.i ≫ (G.innerIso g).hom ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom

/-- The union of the enlarged apartments `h · Ã(S')` of `H` whose maximal split torus contains
the image of `j : A ⟶ H` (KP's `B̃(H)_A` for a split torus `A`). -/
def enlargedTorusLocus (B' : IntegerValuationBuildingData v H)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (j : A.toGrp ⟶ H) :
    Set B'.EnlargedBuilding :=
  {y | ∃ (h : rationalPoints H) (ψ : A ⟶ B'.S),
    j = CommGroupScheme.groupHom ψ ≫ B'.i ≫ (H.innerIso h).hom ∧
      y ∈ Set.range (B'.enlargedTranslatedApartmentMap h)}

/-- The point `h · (φ_* v + y₀)` of `B̃(H)`. -/
def enlargedChartTranslate (B' : IntegerValuationBuildingData v H)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (h : rationalPoints H) (φ : T ⟶ B'.S)
    (y₀ : B'.EnlargedApartment) (w : V T) : B'.EnlargedBuilding :=
  B'.enlargedTranslatedApartmentMap h (B'.enlargedTranslation (cocharacterMapReal φ w) +ᵥ y₀)

/-- The conditions (1)–(3) of KP Definition 14.5.1, in the enlarged form of Remark 14.5.2,
for the torus `g S g⁻¹` and the point `h · y₀` (as in
`ValuationBuildingData.IsAdaptedChart`). -/
structure IsAdaptedChart (B : IntegerValuationBuildingData v G)
    (B' : IntegerValuationBuildingData v H) (f : G ⟶ H) (g : rationalPoints G)
    (x₀ : B.EnlargedApartment) (h : rationalPoints H) (φ : B.S ⟶ B'.S)
    (y₀ : B'.EnlargedApartment) : Prop where
  /-- `f` maps `g S g⁻¹` into `h S' h⁻¹` through `φ`. -/
  isChartTorusMap : IsChartTorusMap B B' f g h φ
  /-- Condition (1). -/
  normalizer_orbit : ∀ n : normalizerPoints B.i, ∃ u : V B.S,
    rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
        B'.enlargedTranslatedApartmentMap h y₀ =
      B'.enlargedChartTranslate h φ y₀ u
  /-- Condition (2). -/
  normalizer_equivariant : ∀ (n : normalizerPoints B.i) (w w' : V B.S),
    n • (B.enlargedTranslation w +ᵥ x₀) = B.enlargedTranslation w' +ᵥ x₀ →
      rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
          B'.enlargedChartTranslate h φ y₀ w =
        B'.enlargedChartTranslate h φ y₀ w'
  /-- Condition (3). -/
  stabilizer_le : ∀ w : V B.S,
    B.enlargedStabilizer
        (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation w +ᵥ x₀)) ≤
      (B'.enlargedStabilizer (B'.enlargedChartTranslate h φ y₀ w)).comap
        (rationalPoints.map f)

/-- KP Definition 14.5.1 with Remark 14.5.2 over a field with an integer-valued valuation (as in
`ValuationBuildingData.IsAdaptedPair`). -/
structure IsAdaptedPair (B : IntegerValuationBuildingData v G)
    (B' : IntegerValuationBuildingData v H) (f : G ⟶ H)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (aG : A.toGrp ⟶ G)
    (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding) : Prop where
  /-- `ỹ ∈ B̃(H)_{A_G}`. -/
  mem_enlargedTorusLocus : y ∈ B'.enlargedTorusLocus (aG ≫ f)
  /-- Conditions (1)–(3) for every maximal split torus whose apartment contains `x̃`. -/
  isAdaptedChart : ∀ (g : rationalPoints G) (x₀ : B.EnlargedApartment),
    B.enlargedTranslatedApartmentMap g x₀ = x →
      ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment),
        B'.enlargedTranslatedApartmentMap h y₀ = y ∧ IsAdaptedChart B B' f g x₀ h φ y₀

end Langlands.Geometry.Building.IntegerValuationBuildingData
