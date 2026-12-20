import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsion
import Langlands.Endoscopy.TwistedConjugacy

/-! # Lifting the prime-to-residue-characteristic point of a diagram -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable CharZeroLocalField

universe u v

/-- Finite order prime to `p`, with the exponent allowed to vary. -/
def DiagramTorsion (p : ℕ) {G : Type v} [Group G] (x : G) : Prop :=
  ∃ n : ℕ, 0 < n ∧ p.Coprime n ∧ x ^ n = 1

/-- A point on the quotient torus satisfying the twisted Galois equation
lifts to a prime-to-`p` point satisfying that equation on the original torus. -/
def DiagramTorsionLiftStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (T H : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp → IsTorus H.toGrp →
    ∀ (M : IntegralModel ↥𝒪[F] F T.toGrp), IsReductive M.group →
    ∀ (θ : Aut T.toGrp) (π : T.toGrp ⟶ H.toGrp),
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let f := affinePointsTarget T.toGrp π A
    let τ := affinePointsTarget T.toGrp θ.asIso.hom A
    Function.Surjective f →
    (∀ x, f x = 1 ↔ ∃ t, x = t * (τ t)⁻¹) →
    ∀ z : TwistedConjugacy.Cocycle Γ (affinePoints T.toGrp A),
    IsLocallyConstant z.val → (∀ i : separableInertia F, z.val i.val = 1) →
    (∀ σ, DiagramTorsion (residueChar F) (z.val σ)) →
    ∀ b : affinePoints H.toGrp A, DiagramTorsion (residueChar F) b →
    (∀ σ : Γ, σ • b = f (z.val σ) * b) →
    ∃ ρ ∈ unramifiedUnit M, DiagramTorsion (residueChar F) ρ ∧
      f ρ = b ∧ ∀ σ : Γ, σ • ρ = z.val σ * ρ


end Langlands.Endoscopy.Weighted
