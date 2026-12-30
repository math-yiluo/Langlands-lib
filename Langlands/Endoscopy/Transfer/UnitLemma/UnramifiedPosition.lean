import Langlands.Endoscopy.Weighted.DiagramEpsilonTorus

/-! # Integral position for a torsion point with unramified centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted CharZeroLocalField LocalGalois.Separable

/-- The converse direction of Waldspurger §5.3(iv). The transporter
is defined over the maximal unramified extension. -/
def UnramifiedPositionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive H →
    ∀ M : IntegralModel ↥𝒪[F] F H, IsReductive M.group →
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    ∀ ε : H.affinePoints A, DiagramTorsion (residueChar F) ε →
    ∀ α : Aut H, H.affinePointsTarget α.asIso.hom A = (MulAut.conj ε).toMonoidHom →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ H), IsConnectedFixed α i →
    ∀ N : IntegralModel ↥𝒪[F] F D, IsReductive N.group →
    ∃ x ∈ (H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range,
      x⁻¹ * ε * x ∈ unramifiedUnit M ∧
      (∀ σ : Γ, (σ • x) * x⁻¹ ∈ (D.affinePointsTarget i A).range) ∧
      ∀ σ : Γ, (σ • (x⁻¹ * ε * x)) * (x⁻¹ * ε * x)⁻¹ = (σ • ε) * ε⁻¹

end Langlands.Endoscopy.Transfer.UnitLemma
