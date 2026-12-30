import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent

/-! # Cyclic descent through Weil restriction over a maximal unramified field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Fixed points and positive depth in the Weil restriction of a scalar extension.
The cyclic field extension is given as an abstract algebra. Both building data
are over the same maximal unramified field. -/
def CyclicWeilDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [Algebra (UnramifiedClosure F) L]
    [FiniteDimensional (UnramifiedClosure F) L] [IsGalois (UnramifiedClosure F) L]
    [IsCyclic (L ≃ₐ[UnramifiedClosure F] L)],
    ¬ ringChar 𝓀[F] ∣ Module.finrank (UnramifiedClosure F) L →
    ∀ (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffineHom G.X.hom]
      (hG : IsConnectedReductive G),
      haveI := hG.smooth
      let H := weilRestriction (UnramifiedClosure F) L (baseChanged (UnramifiedClosure F) L G)
      ∀ (θ : (L ≃ₐ[UnramifiedClosure F] L) →* Aut H)
        (c : G ⟶ H),
        IsFixedPointRepresentation θ c →
        (∀ (σ : L ≃ₐ[UnramifiedClosure F] L) (y : rationalPoints H),
          weilRationalPointsEquiv (UnramifiedClosure F) L
              (baseChanged (UnramifiedClosure F) L G)
              (rationalPoints.map (θ σ).asIso.hom y) =
            rationalConjugate (UnramifiedClosure F) L G σ
              (weilRationalPointsEquiv (UnramifiedClosure F) L
                (baseChanged (UnramifiedClosure F) L G) y)) →
        (∀ g : rationalPoints G,
          weilRationalPointsEquiv (UnramifiedClosure F) L
              (baseChanged (UnramifiedClosure F) L G) (rationalPoints.map c g) =
            rationalExtend (UnramifiedClosure F) L G g) →
      ∀ (BG : MaximalUnramified.BuildingData F G) (hZG : IsTorus BG.centralizer.Z)
        (BH : MaximalUnramified.BuildingData F H)
        (hZH : IsTorus BH.centralizer.Z)
        (ρ : (L ≃ₐ[UnramifiedClosure F] L) →* Equiv.Perm BH.ReducedBuilding),
        MaximalUnramified.IsThetaBuildingAction F θ BH ρ →
      ∃ emb : BG.ReducedBuilding → BH.ReducedBuilding,
        MaximalUnramified.IsFixedPointEmbedding BG BH c ρ emb ∧
        ∀ g : rationalPoints G, ∃ (h : rationalPoints H) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
          (∀ x : BG.Apartment, emb (g • BG.apartmentMap x) = h • BH.apartmentMap (a x)) ∧
          ∀ (x : BG.Apartment) (r : ℝ≥0), 0 < r →
            MaximalUnramified.IsFixedPointDescent F θ c
              ((BG.minimalCongruentMoyPrasad hZG x r).map (MulAut.conj g).toMonoidHom)
              ((BH.minimalCongruentMoyPrasad hZH (a x) r).map (MulAut.conj h).toMonoidHom)

end Langlands.Geometry.Building
