import Langlands.Endoscopy.Weighted.DiagramEpsilonTorus
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Unramifiedness from stable integral position -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted CharZeroLocalField

/-- The forward direction of Waldspurger §5.3(iv). A stable integral
representative gives a reductive model of the quasi-split connected centralizer. -/
def StablePositionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive H →
    ∀ M : IntegralModel ↥𝒪[F] F H, IsReductive M.group →
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    ∀ ε : H.affinePoints A, DiagramTorsion (residueChar F) ε →
    ∀ α : Aut H, H.affinePointsTarget α.asIso.hom A = (MulAut.conj ε).toMonoidHom →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ H), IsConnectedFixed α i →
    IsQuasiSplit D → ∀ x : H.affinePoints A, x⁻¹ * ε * x ∈ unramifiedUnit M →
      (∀ σ : Γ, (σ • x) * x⁻¹ ∈ (D.affinePointsTarget i A).range) →
      ∃ N : IntegralModel ↥𝒪[F] F D, IsReductive N.group

end Langlands.Endoscopy.Transfer.UnitLemma
