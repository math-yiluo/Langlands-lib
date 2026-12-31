import Langlands.Endoscopy.Weighted.DiagramJordan
import Langlands.Endoscopy.Weighted.TransportedTwist

/-! # Integrality of the Jordan factors in a central translate -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

/-- The support step in Waldspurger §5.4. A common prime-to-`p` exponent
on the central discrepancy suffices for descent of the unipotent part. -/
def StableJordanSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H)
    (M : IntegralModel ↥𝒪[F] F H), IsReductive M.group →
    letI : IsAffineHom H.X.hom := hH.isAffineHom
    letI : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    letI : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
    letI : TopologicalSpace (H.affinePoints A) := H.affinePointsTopologicalSpace A
    let p := residueChar F
    ∀ (z : Γ → H.affinePoints A), (∀ σ, z σ ∈ Subgroup.center _) →
    (∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ ∀ σ, z σ ^ m = 1) →
    ∀ ε u : H.affinePoints A, Commute ε u → DiagramTorsion p ε → IsTopUnipotent p u →
    ε * u ∈ unramifiedUnit M → (∀ σ : Γ, σ • (ε * u) = z σ * (ε * u)) →
    ε ∈ unramifiedUnit M ∧ (∀ σ : Γ, σ • ε = z σ * ε) ∧
      ∃ v ∈ M.integralPoints, IsTopUnipotent p v ∧ twistRationalMap F H v = u

end Langlands.Endoscopy.Transfer.UnitLemma
