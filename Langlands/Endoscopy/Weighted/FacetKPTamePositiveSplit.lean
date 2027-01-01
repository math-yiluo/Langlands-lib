import Langlands.Endoscopy.Weighted.FacetKPTamePositive
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal

/-! # Positive-depth Lie descent over a tame splitting extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie Pointwise

universe u
set_option backward.isDefEq.respectTransparency false

/-- Positive-depth descent of the Moy–Prasad Lie lattices when the upper group
admits a maximal algebraic torus split over the upper field. -/
def KPLieTameDescentPositiveDepthSplitStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      ∀ e : ℕ, IsRamificationIndex F l e → ¬ ringChar 𝓀[F] ∣ e →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (_hsplit : HasSplitMaximalTorus (baseChanged F l G))
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
      ∀ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
        𝔅.IsTameDescentEmbedding F l G hG e ρ emb →
      ∀ (hP : (𝔅.datum F G hG).base.SatisfiesApartmentAxioms)
        (hL : (kpLieFiltration (𝔅.datum F G hG) hP).IsAdjointCompatible)
        (hPl : (𝔅.datum l (baseChanged F l G)
          (isConnectedReductive_baseChanged F l G hG)).base.SatisfiesApartmentAxioms)
        (hLl : (kpLieFiltration (𝔅.datum l (baseChanged F l G)
          (isConnectedReductive_baseChanged F l G hG)) hPl).IsAdjointCompatible)
        (y : 𝔅.building F G hG) (r : ℝ), 0 < r → ∀ X : GenericLie 𝒪[F] G,
        X ∈ (kpLieFiltration (𝔅.datum F G hG) hP).lieFiltrationOnBuilding hL y r ↔
          GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X ∈
            (kpLieFiltration (𝔅.datum l (baseChanged F l G)
              (isConnectedReductive_baseChanged F l G hG)) hPl).lieFiltrationOnBuilding hLl
              (emb y) ((e : ℝ) * r)

end Langlands.Endoscopy.Weighted.Facet
