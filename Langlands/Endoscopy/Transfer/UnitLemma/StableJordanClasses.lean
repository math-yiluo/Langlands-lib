import Langlands.Endoscopy.Weighted.DiagramJordan
import Langlands.Endoscopy.Weighted.TransportedTwist
import Langlands.Endoscopy.Weighted.DiagramEpsilonTorus

/-! # Rational classes meeting the integral central translate -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

/-- The group part of the representative comparison of Waldspurger §5.4.
The fixed group is connected by construction. The centralizer inclusion is
the part of strong regularity needed to compare rational conjugators. -/
def StableJordanClassesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive H →
    ∀ M : IntegralModel ↥𝒪[F] F H, IsReductive M.group →
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
    letI : TopologicalSpace (H.affinePoints A) := H.affinePointsTopologicalSpace A
    let p := residueChar F
    ∀ ε ∈ unramifiedUnit M, DiagramTorsion p ε →
    let z := fun σ : Γ => (σ • ε) * ε⁻¹
    (∀ σ, z σ ∈ Subgroup.center _) →
    ∃ α : Aut H, (∀ x, H.affinePointsTarget α.asIso.hom A x = ε * x * ε⁻¹) ∧
      (∃ D, ∃ i : D ⟶ H, IsConnectedFixed α i) ∧
      ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ H), IsConnectedFixed α i →
        ∃ hD : IsConnectedReductive D, ∃ N : IntegralModel ↥𝒪[F] F D, IsIntersectedModel i N M ∧
        letI : IsAffineHom D.X.hom := hD.isAffineHom
        letI : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
        letI : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
        let j := D.affinePointsTarget i A
        let r := twistRationalMap F H
        let s := twistRationalMap F D
        let f := rationalPoints.map i
        let L := fun a => ε * j a
        let C := fun v => L (s v)
        ∀ u : D.affinePoints A, (∀ σ : Γ, σ • u = u) → IsTopUnipotent p (j u) →
        Subgroup.centralizer ({L u} : Set _) ≤ j.range →
        let S := {v : rationalPoints D | ∃ d, d⁻¹ * u * d = s v}
        let T := {b ∈ unramifiedUnit M | (∀ σ : Γ, σ • b = z σ * b) ∧ ∃ x, x⁻¹ * L u * x = b}
        (∀ v ∈ S, IsTopUnipotent p v ∧ (C v ∈ T ↔ v ∈ N.integralPoints)) ∧
        (∀ b ∈ T, ∃ v ∈ S, v ∈ N.integralPoints ∧
          ∃ k ∈ M.integralPoints, (r k)⁻¹ * C v * r k = b) ∧
        (∀ v ∈ S, ∀ w ∈ S, ∀ x, (r x)⁻¹ * C v * r x = C w ↔
          ∃ a, f a = x ∧ a⁻¹ * v * a = w) ∧
        (∀ v ∈ S, ∀ x, (r x)⁻¹ * C v * r x ∈ unramifiedUnit M →
          ∃ a, ∃ k ∈ M.integralPoints, x = f a * k ∧ a⁻¹ * v * a ∈ N.integralPoints)

end Langlands.Endoscopy.Transfer.UnitLemma
