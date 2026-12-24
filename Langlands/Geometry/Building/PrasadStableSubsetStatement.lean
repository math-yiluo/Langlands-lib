import Langlands.BruhatTits.IntegralModels.UnramifiedNeutralModelDescent
import Langlands.Geometry.Building.KPLocalMoyPrasadGroups
import Langlands.GroupScheme.IntegralModel.UnramifiedBuildingSemilinearAction

/-! # The connected fixer of a Galois-stable bounded subset -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

private instance subsetExtendedAffineHom {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

/-- Descend both component models under setwise Galois stability. The neutral
integral subgroup is the inverse image of the intersection of point parahorics. -/
def PrasadStableSubsetStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    IsConnectedReductive G →
    ∀ (B : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G))
      (A : MaximalUnramified.SemilinearApartmentData B)
      (E : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G))
      (Ω : Set B.Apartment), Ω.Nonempty →
      (∀ f : B.Apartment →ᵃ[ℝ] ℝ, BddAbove (f '' Ω)) →
      (∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F, A.apartment σ '' Ω = Ω) →
      ∃ (D : RelativeComponentModelData ↥𝒪[F] F G)
        (M : RelativeComponentModelData (fixedFieldIntegers F) (inertiaFixedField F)
          (baseChanged F (inertiaFixedField F) G)),
        Nonempty (UnramifiedComponentModelRecovery D M) ∧
        M.full.integralPoints = characterValuationKernel (MaximalUnramified.valuation F)
          (baseChanged F (inertiaFixedField F) G) ⊓ B.pointwiseFixer (B.apartmentMap '' Ω) ∧
        M.neutral.integralPoints = E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' Ω) ∧
        D.neutral.integralPoints = M.neutral.integralPoints.comap
          (rationalExtend F (inertiaFixedField F) G) ∧
        ∃ hZ : IsTorus B.centralizer.Z,
          M.neutral.integralPoints = ⨅ x ∈ Ω, B.moyPrasad hZ x 0

end Langlands.Geometry.Building
