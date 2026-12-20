import Langlands.Endoscopy.Weighted.JordanDiscriminant
import Langlands.Endoscopy.Weighted.JordanLogarithm

/-! # The discriminant of a twisted point in logarithmic coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

/-- Twisted Jordan factors give the kernel and discriminant comparison for
  the differential of the actual twisted conjugation automorphism. -/
def TwistedLogDiscriminantStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    WaldspurgerGroupBound F G →
    ∀ {X : Type v} {H : Type w} [Group H] [TopologicalSpace H]
      (B : TwistedSpace (rationalPoints G) X) (i : rationalPoints G →* H) (j : X → H),
      TwistedRealization B i j →
      ∀ (δ ξ : X) (g : rationalPoints G), IsTwistedJordan (residueChar F) B j δ ξ g →
      ∀ α β : Aut G, (∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) →
        (∀ x, rationalPoints.map β.asIso.hom x = B.ad δ x) →
      ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (hD : IsConnectedReductive D)
        (k : D ⟶ G), IsConnectedFixed α k →
        letI : IsAffineHom D.X.hom := hD.isAffineHom
        letI := Lie.instAffineKernelLieRing (R := CommRingCat.of F) (A := F) D
        letI := Lie.instAffineKernelLieAlgebra (R := CommRingCat.of F) (A := F) D
        let τ := Lie.targetEquiv β.asIso F
        ∀ Y, IsSubgroupLog k g Y →
          LinearMap.ker (1 - τ.toLinearMap) =
            (LinearMap.ker (LieAlgebra.ad F _ Y)).map (Lie.targetMapLinear k F) ∧
          LocalField.residueNormalizedAbsoluteValue F (twistedDiscriminant F τ) =
            LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F Y) ∧
          twistedDiscriminantFactor F τ = lieDiscriminantFactor F Y

end Langlands.Endoscopy.Weighted
