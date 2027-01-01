import Langlands.Endoscopy.Weighted.FacetKPTame
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal

/-! # Moy–Prasad Lie descent over a tame splitting extension

The splitting hypothesis concerns the upper group. The split rank of the lower
and upper groups may differ. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- For a tame Galois extension `l/F` over which `G` has a split maximal algebraic
torus, base change detects membership in the Lie lattice at every real depth.
The upper point is the image under the given descent embedding, and the upper
depth is multiplied by the ramification index. -/
def KPLieTameDescentSplitStatement : Prop :=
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
        (y : 𝔅.building F G hG) (r : ℝ) (X : GenericLie 𝒪[F] G),
        X ∈ (kpLieFiltration (𝔅.datum F G hG) hP).lieFiltrationOnBuilding hL y r ↔
          GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X ∈
            (kpLieFiltration (𝔅.datum l (baseChanged F l G)
              (isConnectedReductive_baseChanged F l G hG)) hPl).lieFiltrationOnBuilding hLl
              (emb y) ((e : ℝ) * r)

end Langlands.Endoscopy.Weighted.Facet
