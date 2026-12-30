import Langlands.Endoscopy.Weighted.DiagramEpsilonTorus

/-! # Integral centralizers and stable transporters of tame torsion points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted CharZeroLocalField

universe u

/-- Waldspurger §5.3(ii)–(iii) in a central translate. The conjugator
can be taken in the rational hyperspecial subgroup. -/
def StableTransporterStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive H →
    ∀ M : IntegralModel ↥𝒪[F] F H, IsReductive M.group →
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    ∀ ε ∈ unramifiedUnit M, DiagramTorsion (residueChar F) ε →
    (∀ σ : Γ, (σ • ε) * ε⁻¹ ∈ Subgroup.center (H.affinePoints A)) →
    ∃ α : Aut H, (∀ x, H.affinePointsTarget α.asIso.hom A x = ε * x * ε⁻¹) ∧
      (∃ D, ∃ i : D ⟶ H, IsConnectedFixed α i) ∧
      ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ H), IsConnectedFixed α i →
        IsConnectedReductive D ∧ IsClosedSubgroup i ∧
        (∃ N : IntegralModel ↥𝒪[F] F D, IsIntersectedModel i N M) ∧
        let j := D.affinePointsTarget i A
        let r := twistRationalMap F H
        ∀ x : H.affinePoints A, x⁻¹ * ε * x ∈ unramifiedUnit M →
          (∀ σ : Γ, (σ • x) * x⁻¹ ∈ j.range) →
          ∃ (d : D.affinePoints A) (k : rationalPoints H), k ∈ M.integralPoints ∧
            x = j d * r k ∧ (r k)⁻¹ * ε * r k = x⁻¹ * ε * x

end Langlands.Endoscopy.Transfer.UnitLemma
