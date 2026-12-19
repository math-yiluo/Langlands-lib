import Langlands.Endoscopy.Weighted.JordanLogarithm
import Langlands.Endoscopy.Weighted.IntegralFixed
import Langlands.Endoscopy.Weighted.HyperspecialExponential
import Langlands.Endoscopy.Weighted.JordanSupport

/-! # Restricting the twisted hyperspecial unit to a connected centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

/-- Intersection model, support in a product with the hyperspecial subgroup,
and the characteristic function of the Lie lattice on the centralizer. -/
def JordanUnitStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    WaldspurgerGroupBound F G →
    ∀ {X : Type v} {H : Type w} [Group H] [TopologicalSpace H]
      (B : TwistedSpace (rationalPoints G) X) (U : TwistedUnit B), U.K = M.integralPoints →
      ∀ (i : rationalPoints G →* H) (j : X → H), TwistedRealization B i j →
      ∀ (δ ξ : X) (g : rationalPoints G), IsTwistedJordan (residueChar F) B j δ ξ g →
      U.test B ξ ≠ 0 →
      ∀ α : Aut G, (∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) →
        (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
        ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (k : D ⟶ G), IsConnectedFixed α k →
        ∃ hD : IsConnectedReductive D,
          letI : IsAffineHom D.X.hom := hD.isAffineHom
          letI : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
          letI : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
          letI := rationalAdjointAction D
          let f := rationalPoints.map k
          IsClosedEmbedding f ∧
          (∀ x, U.test B (B.conj x δ) ≠ 0 → ∃ d, ∃ κ ∈ U.K, x = f d * κ) ∧
          (∃! Y, IsSubgroupLog k g Y) ∧
          ∃ (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M k),
            IsReductive N.group ∧ IsClosedSubgroup e.hom ∧ N.integralPoints = U.K.comap f ∧
            ∀ Y, IsSubgroupLog k g Y →
              let S := MulAction.stabilizer (rationalPoints D) Y
              IsClosed (S : Set (rationalPoints D)) ∧ S.map f ≤ B.centralizer δ ∧
              (∀ d, U.test B (B.conj (f d) δ) =
                (hyperspecialLattice N).indicator (fun _ => (1 : ℂ)) (d⁻¹ • Y)) ∧
              (Y ∈ hyperspecialLattice N ↔ g ∈ U.K) ∧
              (Lie.targetMapLinear k F Y ∈ hyperspecialLattice M ↔ g ∈ U.K)

end Langlands.Endoscopy.Weighted
