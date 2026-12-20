import Langlands.Endoscopy.Weighted.GeometricFixedCoset

/-! # Integral Frobenius equations at finite unramified levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalGalois.Separable

universe u v

/-- The reversed product of the conjugates of `a` over some positive
period is trivial, in the convention `a = (σ • b)⁻¹ * b`. -/
def PeriodicDefect {Γ : Type u} {H : Type v} [Group Γ] [Group H]
    [MulDistribMulAction Γ H] (σ : Γ) (a : H) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (fun x : H => (σ • x) * a)^[n] 1 = 1

/-- A common Galois element for the unramified integral subgroups, with
the Lang equation restricted to defects of finite period. -/
def UnramifiedUnitLangStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    ∃ σ : Γ, ∀ (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    let K := unramifiedUnit M
    let j := (GaloisPoint.extend F (SeparableClosure F) G).comp
      (rationalCoeffEquiv F G).toMonoidHom
    M.integralPoints = K.comap j ∧
    (∀ x ∈ K, (∃ n : ℕ, 0 < n ∧ (σ ^ n) • x = x) ∧
      ∀ τ : Γ, τ • x ∈ K ∧ ∃ n : ℕ, τ • x = (σ ^ n) • x) ∧
    ∀ a ∈ K, PeriodicDefect σ a ↔ ∃ b ∈ K, (σ • b)⁻¹ * b = a

end Langlands.Endoscopy.Weighted
