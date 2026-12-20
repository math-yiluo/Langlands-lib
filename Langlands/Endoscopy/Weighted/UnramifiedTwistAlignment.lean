import Langlands.Endoscopy.Weighted.TransportedTwist
import Langlands.Endoscopy.Weighted.UnramifiedUnitLang
import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsion

/-! # Unramified integral representatives with central Galois defects -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v

/-- If the two rational twisted points are integral, one can adjust the
transporter on the right by the neutral centralizer, preserving its target
and making every Galois defect central. -/
def UnramifiedTwistAlignmentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ {X : Type v} {B : TwistedSpace (G.affinePoints A) X} (T : HyperspecialTwistData M B),
    T.base ∈ T.unit →
    ∀ y ∈ twistLocus Γ ⊤ T.I, B.conj y⁻¹ T.base ∈ T.unit →
      ∃ d ∈ T.N, let k := y * d
        k ∈ unramifiedUnit M ∧ B.conj k⁻¹ T.base = B.conj y⁻¹ T.base ∧
        ∀ σ : Γ, (σ • k)⁻¹ * k ∈ twistCenter (B.ad T.base).toMonoidHom

end Langlands.Endoscopy.Weighted
