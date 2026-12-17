import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.GroupScheme.Lie.AffineBracket
import Langlands.GroupScheme.Lie.KernelTargetMaps

/-! # The discriminant in twisted Jordan descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u

/-- `σ` and `τ` are the actions of the prime-to-residue-characteristic part
and the full twisted point, respectively. The subgroup `D` is supplied with
the fixed tangent space of `σ`. The exponential and unipotence tests take
place on `D`, and the discriminants use the residue-normalized absolute value. -/
def JordanDiscriminantStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G D : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (hD : IsConnectedReductive D) (i : D ⟶ G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffineHom D.X.hom := hD.isAffineHom
    letI : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
    letI : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
    letI := Lie.instAffineKernelLieRing (R := CommRingCat.of F) (A := F) D
    letI := Lie.instAffineKernelLieAlgebra (R := CommRingCat.of F) (A := F) D
    ∀ (σ τ : Additive (lieKernel G F) ≃ₗ[F] Additive (lieKernel G F))
      (X : Additive (lieKernel D F)) (u : rationalPoints D),
      IsClosedSubgroup i →
      (∃ m : ℕ, 0 < m ∧ (residueChar F).Coprime m ∧ σ.toLinearMap ^ m = 1) →
      LinearMap.range (Lie.targetMapLinear i F) = LinearMap.ker (1 - σ.toLinearMap) →
      Commute σ.toLinearMap τ.toLinearMap →
      τ.toLinearMap = adjoint G F (AffineWeil.sectionsCoeffEquiv F G (rationalPoints.map i u)) *
        σ.toLinearMap →
      IsTopUnipotent (residueChar F) u → IsLieExponential D X u →
      LinearMap.ker (1 - τ.toLinearMap) =
        (LinearMap.ker (LieAlgebra.ad F _ X)).map (Lie.targetMapLinear i F) ∧
      LocalField.residueNormalizedAbsoluteValue F (twistedDiscriminant F τ) =
        LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F X) ∧
      twistedDiscriminantFactor F τ = lieDiscriminantFactor F X

end Langlands.Endoscopy.Weighted
