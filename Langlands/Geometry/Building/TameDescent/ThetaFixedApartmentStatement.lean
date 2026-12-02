import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding

/-!
# The fixed apartment of a maximal split torus of `(H^Θ)^0` (KP 12.1.4, 12.4.1, 12.4.6)

`ThetaFixedApartmentStatement` states that, in the setting of KP Theorem 12.7.1 over the
maximal unramified extension `K` and under the reduction of KP 12.3.2, the points of the
reduced building of `H` fixed by `Θ` and by the bounded part `S(K)^1` of the maximal split
torus `S` of `G = (H^Θ)^0` form a normalizer-equivariant affine copy of the apartment of `S`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- **The fixed apartment of `S` (KP 12.1.4, 12.4.1 corrected, 12.4.6).** In the setting of
`FiniteGroupBuildingExistenceStatement`, let `S` be the maximal split torus of the building
data of `G` and `S(K)^1` its bounded part (`characterValuationKernel`). There are `h ∈ H(K)`,
a homomorphism `f : S → S_H` to the maximal split torus of the building data of `H` with
`h f(s) h⁻¹ = s` in `H`, and an affine map `a : A(S) → A(S_H)` whose linear part is induced by
`f`, such that the chart `x ↦ h · a(x)` is injective and equivariant for the normalizer of `S`,
and its image is exactly the set of points of the reduced building of `H` fixed by every
`ρ(t)` and by `S(K)^1`. -/
def ThetaFixedApartmentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom],
    IsConnectedReductive H →
    ∀ (Θ : Type u) [Group Θ] [Finite Θ], ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (C : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (c : C ⟶ H), IsFixedPointRepresentation θ c →
    ∀ (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
      (j : G ⟶ C), IsOpenImmersion j.hom.hom.left → IsConnectedReductive G →
      IsCentralSplitToriCentral (j ≫ c) →
    ∀ (BH : MaximalUnramified.BuildingData F H) (BG : MaximalUnramified.BuildingData F G)
      (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      MaximalUnramified.IsThetaBuildingAction F θ BH ρ →
      ∃ (h : rationalPoints H) (f : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
        CommGroupScheme.groupHom f ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ j ≫ c ∧
        a.linear.comp (rootAnnihilator BG.i).mkQ =
          (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f) ∧
        Function.Injective a ∧
        (∀ (n : normalizerPoints BG.i) (x : BG.Apartment),
          BH.translatedApartmentMap h (a (n • x)) =
            rationalPoints.map (j ≫ c) (n : rationalPoints G) •
              BH.translatedApartmentMap h (a x)) ∧
        (∀ (x : BG.Apartment) (t : Θ),
          ρ t (BH.translatedApartmentMap h (a x)) = BH.translatedApartmentMap h (a x)) ∧
        ∀ y : BH.ReducedBuilding, (∀ t : Θ, ρ t y = y) →
          (∀ s ∈ characterValuationKernel (MaximalUnramified.valuation F) BG.S.toGrp,
            rationalPoints.map (BG.i ≫ j ≫ c) s • y = y) →
          ∃ x : BG.Apartment, BH.translatedApartmentMap h (a x) = y

end Langlands.Geometry.Building
