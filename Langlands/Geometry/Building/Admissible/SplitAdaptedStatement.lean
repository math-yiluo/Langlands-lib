import Langlands.Geometry.Building.Admissible.IntegerAdapted
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData

/-!
# Adapted pairs for split groups (KP Lemma 14.8.2)

Let `ℓ` be a finite extension of the maximal unramified extension `K = F^ur` of a
nonarchimedean local field `F` (for instance `ℓ = K`), with its normalized valuation, and let
`G ⊆ H` be split connected reductive `ℓ`-groups. If `x̃ ∈ B̃(G)` is special and
`ỹ ∈ B̃(H)_{A_G}` satisfies `G(ℓ)_x̃ ⊆ H(ℓ)_ỹ`, then `(x̃, ỹ)` is a pair of adapted points. In
particular, adapted pairs exist.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

/-- **KP Lemma 14.8.2** over a finite extension of `K = F^ur`. Let `F` be a nonarchimedean local
field, `ℓ` a finite extension of `K = inertiaFixedField F` with a surjective integer-valued
valuation `vℓ` extending a power `v^e` of the normalized valuation `v` of `K`, and `f : G ⟶ H`
a closed immersion of `ℓ`-groups with building data `B` of `G` and `B'` of `H` over `vℓ`. Assume
that `G` and `H` are split (the maximal split tori `B.i`, `B'.i` are maximal tori), and let
`aG : A → G` be the split component `A_G` of `G`. Then:
1. if the reduced part of `x̃ ∈ B̃(G)` is special, `ỹ ∈ B̃(H)` lies in `B̃(H)_{A_G}`, and
   `f(G(ℓ)_x̃) ⊆ H(ℓ)_ỹ` for the full stabilizers, then `(x̃, ỹ)` is adapted;
2. some pair `(x̃, ỹ)` is adapted. -/
def SplitAdaptedStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ]
    (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))), Function.Surjective vℓ →
    ∀ e : ℕ, (∀ a : inertiaFixedField F,
        vℓ (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e) →
    ∀ (G H : GroupScheme (Spec (CommRingCat.of ℓ))) [IsAffineHom G.X.hom]
      [IsAffineHom H.X.hom] (f : G ⟶ H), IsClosedSubgroup f →
    ∀ (B : IntegerValuationBuildingData vℓ G) (B' : IntegerValuationBuildingData vℓ H),
      IsMaximalTorus B.i → IsMaximalTorus B'.i →
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of ℓ))) (aG : A.toGrp ⟶ G),
      IsSplitComponent aG →
      (∀ (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding),
        B.apartment.IsSpecialBuildingPoint x.1 →
        y ∈ B'.enlargedTorusLocus (aG ≫ f) →
        B.enlargedStabilizer x ≤ (B'.enlargedStabilizer y).comap (rationalPoints.map f) →
          IsAdaptedPair B B' f aG x y) ∧
      ∃ (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding), IsAdaptedPair B B' f aG x y

end Langlands.Geometry.Building
