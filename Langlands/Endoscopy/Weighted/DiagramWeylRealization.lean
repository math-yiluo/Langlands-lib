import Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbit
import Langlands.Endoscopy.Weighted.DiagramWeylCorrection

/-! # Realizing a Weyl cocycle by a torus transporter -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

/-- A locally constant family of normalizers satisfying the cocycle law
modulo a maximal torus of a quasi-split group can be realized, modulo that
torus, by one geometric transporter. -/
def DiagramWeylRealizationStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))}, IsQuasiSplit G →
    ∀ {R : CommGroupScheme (Spec (CommRingCat.of F))} (r : R.toGrp ⟶ G),
    IsMaximalTorus r →
    let A := CommAlgCat.of F K
    let Γ := K ≃ₐ[F] K
    let T := (affinePointsTarget R.toGrp r A).range
    ∀ n : Γ → G.affinePoints A, IsLocallyConstant n →
    (∀ σ, T.map (MulAut.conj (n σ)).toMonoidHom = T) →
    (∀ σ τ, (n (σ * τ))⁻¹ * (n σ * (σ • n τ)) ∈ T) →
    ∃ c : G.affinePoints A, ∀ σ : Γ, (n σ)⁻¹ * (c * (σ • c)⁻¹) ∈ T


end Langlands.Endoscopy.Weighted
