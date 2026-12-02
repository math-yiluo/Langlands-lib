import Langlands.Geometry.Building.Admissible.IntegerAdapted
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData

/-!
# Tori through points with nested stabilizers (KP Lemma 14.8.1)

Let `ℓ` be a finite extension of the maximal unramified extension `K = F^ur` of a
nonarchimedean local field `F` (for instance `ℓ = K`), with its normalized valuation, and let
`G ⊆ H` be connected reductive `ℓ`-groups. If `x̃ ∈ B̃(G)` and `ỹ ∈ B̃(H)` satisfy
`G(ℓ)^1_x ⊆ H(ℓ)^1_y`, then every maximal split torus of `G` whose apartment contains `x̃` lies
in a maximal split torus of `H` whose apartment contains `ỹ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

/-- **KP Lemma 14.8.1** over a finite extension of `K = F^ur`. Let `F` be a nonarchimedean local
field, `ℓ` a finite extension of `K = inertiaFixedField F` with a surjective integer-valued
valuation `vℓ` extending a power `v^e` of the normalized valuation `v` of `K` (so `vℓ` is the
normalized valuation of `ℓ`), and `f : G ⟶ H` a closed immersion of `ℓ`-groups with building
data `B` of `G` and `B'` of `H` over `vℓ`. If `x̃ ∈ B̃(G)` and `ỹ ∈ B̃(H)` satisfy
`f(G(ℓ)_x̃) ⊆ H(ℓ)_ỹ` for the full stabilizers of the enlarged points (these are
`G(ℓ)^1_x` and `H(ℓ)^1_y`), then for every maximal split torus `g S g⁻¹` of `G` whose enlarged
apartment contains `x̃ = g · x₀` there are `h ∈ H(ℓ)` and `φ : S → S'` such that `f` maps
`g S g⁻¹` into `h S' h⁻¹` through `φ` and the enlarged apartment of `h S' h⁻¹` contains `ỹ`. -/
def StabilizerTorusStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ]
    (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))), Function.Surjective vℓ →
    ∀ e : ℕ, (∀ a : inertiaFixedField F,
        vℓ (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e) →
    ∀ (G H : GroupScheme (Spec (CommRingCat.of ℓ))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] (f : G ⟶ H), IsClosedSubgroup f →
    ∀ (B : IntegerValuationBuildingData vℓ G) (B' : IntegerValuationBuildingData vℓ H)
      (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding),
      B.enlargedStabilizer x ≤ (B'.enlargedStabilizer y).comap (rationalPoints.map f) →
      ∀ (g : rationalPoints G) (x₀ : B.EnlargedApartment),
        B.enlargedTranslatedApartmentMap g x₀ = x →
        ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment),
          IsChartTorusMap B B' f g h φ ∧ B'.enlargedTranslatedApartmentMap h y₀ = y

end Langlands.Geometry.Building
